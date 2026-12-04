; 外發製程完整 ETL 轉換：
;   輸入清理（trim） + 跨欄位檢核 + 計算良品數與狀態標記 + 輸出契約證明
(module "outsourcing_etl")

(type Qty (int 0 1000000))

(transform normalize_outsourcing_row
  (inputs
    (work_date date)
    (today date)
    (output Qty)
    (inspected Qty)
    (defect Qty)
    (reason (str 0 200)))
  (outputs
    (work_date date)
    (good_qty Qty)
    (has_defect bool)
    (clean_reason (str 0 200)))
  (require (<= work_date today) "future")
  (require (<= inspected output) "inspected_gt_output")
  (require (<= defect inspected) "defect_gt_inspected")
  (require (or (= defect 0) (> (len reason) 0)) "reason")
  (emit work_date work_date)
  (emit good_qty (- output defect))
  (emit has_defect (> defect 0))
  (emit clean_reason (trim reason)))
