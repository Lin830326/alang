package alang

import (
	"errors"
	"fmt"
)

// When the encoder encounters constructs it cannot encode accurately into SMT, it must stop rather than substituting defaults like "0" or "true":
// otherwise the solver would prove a different condition, treating relaxations as equivalent and invalid conditions as proven.
// Panic is used here because encoders are mutually recursive and return only strings; the signal is package-internal and always caught by catchSmtGiveUp.

type smtUnencodable struct{ reason string }

func smtGiveUp(reason string) string {
	panic(smtUnencodable{reason})
}

func smtTooDeep() string {
	return smtGiveUp(fmt.Sprintf("the expression is nested deeper than %d levels", maxSmtDepth))
}

func smtNoExactForm() string {
	return smtGiveUp("the expression has no exact SMT form")
}

// smtBaseRate returns the base rate multiplied by expected_prob. Non-constant rates would multiply two unknowns with no exact linear encoding.
func smtBaseRate(opinion *Expr) int64 {
	if opinion.Kind != ExprCall || opinion.Op != "opinion" || opinion.Args[3].Kind != ExprInt {
		smtNoExactForm()
	}
	return opinion.Args[3].Int
}

// catchSmtGiveUp is deferred by error-returning functions to convert the stop signal into an error.
func catchSmtGiveUp(err *error, prefix string) {
	if r := recover(); r != nil {
		stop, ok := r.(smtUnencodable)
		if !ok {
			panic(r)
		}
		*err = errors.New(prefix + stop.reason)
	}
}

// tryEncodeSmt runs an encoding step. When err != nil no usable result exists and callers must treat it like canSmt returning false.
func tryEncodeSmt(encode func() string) (out string, err error) {
	defer catchSmtGiveUp(&err, "")
	return encode(), nil
}

// smtClause encodes a rule condition into SMT accurately. When ok is false, treat it as unsupported by Z3:
// canSmtOpt only checks operators; nesting depth and string constructs are only known during actual encoding.
func smtClause(e *Expr, ctx *smtCtx, allowConsensus bool) (string, bool) {
	if !canSmtOpt(e, allowConsensus) {
		return "", false
	}
	out, err := tryEncodeSmt(func() string { return smtExprCtx(e, ctx) })
	return out, err == nil
}
