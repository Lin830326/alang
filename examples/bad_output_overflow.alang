; 反例：transform 漏寫 defect <= output，導致 good_qty (- output defect) 可能變負數超出 Qty 範圍
(module "bad_output_overflow")

(type Qty (int 0 1000000))

(transform leaky_row
  (inputs (output Qty) (defect Qty))
  (outputs (good_qty Qty))
  (require (> output 0) "output_positive")
  (emit good_qty (- output defect)))
