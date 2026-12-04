; 反例 1：巨集、全域狀態、隱式轉換、違反局部隔離
(module "bad_implicit_cast")

(defmacro unless (c body) (if (not c) body))   ; 禁止：巨集
(var retry_count 0)                             ; 禁止：全域可變狀態

(type Qty (int 0 1000))

(rule broken_row
  (inputs (output Qty) (note (str 0 50)))
  (require (= output "5") "int_vs_str")         ; 禁止：int 與字串比較
  (require (<= ghost output) "uses_ghost")      ; 禁止：存取未宣告的變數
  (require (< note output) "str_lt_int")        ; 禁止：str 與 int 大小比較
  (require (+ output 1) "not_bool"))            ; 禁止：require 不是 bool
