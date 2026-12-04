; 反例 2：條件互相矛盾
;   defect <= inspected <= output，卻又要求 output < defect → 數學上不可能同時成立
(module "bad_contradiction")

(type Qty (int 0 1000000))

(rule contradictory_row
  (inputs (output Qty) (inspected Qty) (defect Qty))
  (require (<= inspected output) "inspected_le_output")
  (require (<= defect inspected) "defect_le_inspected")
  (require (< output defect) "output_lt_defect"))
