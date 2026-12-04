; 反例：死規則（被其他條件吸收）
;   x < 10 已經成立時，x < 20 永遠不可能單獨失敗
(module "bad_dead_require")

(rule redundant_checks
  (inputs (x (int 0 100)))
  (require (< x 10) "lt_10")
  (require (< x 20) "lt_20"))
