; 外發製程回報：單列檢核規則
; 對應 akashic-works/backend/src/outsourcing/rules.ts 的 check()
(module "outsourcing")

(type Qty (int 0 1000000))
(type Reason (str 0 200))

(rule outsourcing_row
  (inputs
    (work_date date)
    (today date)
    (output Qty)
    (inspected Qty)
    (defect Qty)
    (reason Reason))
  (require (<= work_date today) "future")
  (require (<= inspected output) "inspected_gt_output")
  (require (<= defect inspected) "defect_gt_inspected")
  (require (or (= defect 0) (> (len reason) 0)) "reason"))
