package alang

import "fmt"

// inspectMaxFields limits the total fields listed per file. Repeatedly referenced types can expand a few dozen lines into billions of fields.
const inspectMaxFields = 100_000

// UnitInfo describes a unit in a spec. flow, protocol, and world have no input fields and only list kind and name.
type UnitInfo struct {
	Kind       string          `json:"kind"`
	Name       string          `json:"name"`
	Inputs     []FieldInfo     `json:"inputs,omitzero"`
	Outputs    []FieldInfo     `json:"outputs,omitzero"`
	Conditions []ConditionInfo `json:"conditions,omitzero"`
}

// FieldInfo describes a field or the element type of a list (unnamed).
type FieldInfo struct {
	Name   string      `json:"name,omitempty"`
	Kind   TypeKind    `json:"kind"`
	Min    any         `json:"min,omitempty"` // Numeric bound, string length, or list length
	Max    any         `json:"max,omitempty"`
	Scale  int         `json:"scale,omitempty"`
	Values []string    `json:"values,omitempty"`
	Items  *FieldInfo  `json:"items,omitempty"`
	Fields []FieldInfo `json:"fields,omitempty"`
}

// ConditionInfo holds the error code and message for a single condition.
type ConditionInfo struct {
	Code string `json:"code"`
	Note string `json:"note,omitempty"`
}

// InspectUnits lists every unit in a spec along with its required fields and possible error codes.
func InspectUnits(ast ProgramAst) ([]UnitInfo, error) {
	left := inspectMaxFields
	units := []UnitInfo{}
	for _, r := range ast.Rules {
		units = append(units, UnitInfo{Kind: "rule", Name: r.Name, Inputs: inspectFields(r.Resolved, &left), Conditions: inspectConditions(r.Requires)})
	}
	for _, m := range ast.Memories {
		units = append(units, UnitInfo{Kind: "memory", Name: m.Name, Inputs: inspectFields(m.Resolved, &left), Conditions: inspectConditions(m.Invariants)})
	}
	for _, tr := range ast.Transforms {
		units = append(units, UnitInfo{Kind: "transform", Name: tr.Name, Inputs: inspectFields(tr.ResolvedInputs, &left),
			Outputs: inspectFields(tr.ResolvedOutputs, &left), Conditions: inspectConditions(tr.Requires)})
	}
	for _, f := range ast.Flows {
		units = append(units, UnitInfo{Kind: "flow", Name: f.Name})
	}
	for _, p := range ast.Protocols {
		units = append(units, UnitInfo{Kind: "protocol", Name: p.Name})
	}
	for _, w := range ast.Worlds {
		units = append(units, UnitInfo{Kind: "world", Name: w.Name})
	}
	if left < 0 {
		return nil, fmt.Errorf("type expansion exceeded %d fields", inspectMaxFields)
	}
	return units, nil
}

func inspectFields(fields []ResolvedField, left *int) []FieldInfo {
	list := []FieldInfo{}
	for _, f := range fields {
		if *left < 0 {
			break
		}
		info := inspectType(f.Ty, left)
		info.Name = f.Name
		list = append(list, info)
	}
	return list
}

func inspectType(ty RType, left *int) FieldInfo {
	*left--
	info := FieldInfo{Kind: ty.Kind}
	switch ty.Kind {
	case TyInt, TyStr:
		info.Min, info.Max = ty.Min, ty.Max
	case TyDecimal:
		info.Min, info.Max, info.Scale = vmToExternal(ty.Min, ty), vmToExternal(ty.Max, ty), ty.Scale
	case TyEnum:
		info.Values = ty.Values
	case TyRecord:
		info.Fields = inspectFields(ty.Fields, left)
	case TyVec:
		info.Min, info.Max = ty.Min, ty.Max
		items := inspectType(*ty.Elem, left)
		info.Items = &items
	}
	return info
}

func inspectConditions(clauses []RequireClause) []ConditionInfo {
	list := []ConditionInfo{}
	for _, c := range clauses {
		list = append(list, ConditionInfo{Code: c.Code, Note: c.Note})
	}
	return list
}
