package alang

import "fmt"

// inspectMaxFields 是一份檔案最多列出的欄位數。型別可以層層重複引用，幾十行的規格也能展開成幾十億個欄位。
const inspectMaxFields = 100_000

// UnitInfo 是規格裡的一個單元。flow、protocol 和 world 沒有輸入欄位，只列種類和名稱。
type UnitInfo struct {
	Kind       string          `json:"kind"`
	Name       string          `json:"name"`
	Inputs     []FieldInfo     `json:"inputs,omitzero"`
	Outputs    []FieldInfo     `json:"outputs,omitzero"`
	Conditions []ConditionInfo `json:"conditions,omitzero"`
}

// FieldInfo 是一個欄位，或清單裡每一項的型別（沒有名稱）。
type FieldInfo struct {
	Name   string      `json:"name,omitempty"`
	Kind   TypeKind    `json:"kind"`
	Min    any         `json:"min,omitempty"` // 數字的大小、文字的字數或清單的項數
	Max    any         `json:"max,omitempty"`
	Scale  int         `json:"scale,omitempty"`
	Values []string    `json:"values,omitempty"`
	Items  *FieldInfo  `json:"items,omitempty"`
	Fields []FieldInfo `json:"fields,omitempty"`
}

// ConditionInfo 是一條條件的錯誤碼和說明。
type ConditionInfo struct {
	Code string `json:"code"`
	Note string `json:"note,omitempty"`
}

// InspectUnits 列出規格裡的每個單元，和它需要的欄位、會回報的錯誤碼。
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
		return nil, fmt.Errorf("型別展開後超過 %d 個欄位", inspectMaxFields)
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
