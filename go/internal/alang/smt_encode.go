package alang

import (
	"errors"
	"fmt"
)

// 編碼器遇到無法精確轉成 SMT 的內容時必須停下來，不可以改填 "0"、"true" 之類的預設值繼續：
// 那樣求解器證明的就不是原本的條件，放寬會被說成沒有差別，錯的條件會被說成已經證明。
// 這裡用 panic 停止是因為編碼器互相遞迴、只回傳字串；訊號只在套件內部使用，一定由 catchSmtGiveUp 接住。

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

// smtBaseRate 回傳 expected_prob 要乘上的基準率。不是常數時會變成兩個未知數相乘，沒有精確的寫法。
func smtBaseRate(opinion *Expr) int64 {
	if opinion.Kind != ExprCall || opinion.Op != "opinion" || opinion.Args[3].Kind != ExprInt {
		smtNoExactForm()
	}
	return opinion.Args[3].Int
}

// catchSmtGiveUp 給會回傳 error 的函式用 defer 呼叫，把停止訊號變成錯誤。
func catchSmtGiveUp(err *error, prefix string) {
	if r := recover(); r != nil {
		stop, ok := r.(smtUnencodable)
		if !ok {
			panic(r)
		}
		*err = errors.New(prefix + stop.reason)
	}
}

// tryEncodeSmt 執行一段編碼。err 不是 nil 時沒有可用的結果，呼叫端要比照 canSmt 回傳 false 處理。
func tryEncodeSmt(encode func() string) (out string, err error) {
	defer catchSmtGiveUp(&err, "")
	return encode(), nil
}

// smtClause 把規則裡的一段條件精確編碼成 SMT。ok 為 false 時一律當成 Z3 不支援：
// canSmtOpt 只看運算子，巢狀深度與文字要實際編碼才知道。
func smtClause(e *Expr, ctx *smtCtx, allowConsensus bool) (string, bool) {
	if !canSmtOpt(e, allowConsensus) {
		return "", false
	}
	out, err := tryEncodeSmt(func() string { return smtExprCtx(e, ctx) })
	return out, err == nil
}
