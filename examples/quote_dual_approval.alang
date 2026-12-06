; 報價單雙主管聯合簽核（對標 akashic-works 報價模組需求）：
;   - rule quote_math 驗證報價 >= 成本且折扣 <= 30%
;   - flow quote_approval 要求 send_quote 必經「業務主管」與「生管主管」雙關核准，且必經 quote_math 規則檢核
;   - 退回重算皆有 max_loops 3 上限
(module "quote_dual_approval")

(rule quote_math
  (inputs
    (cost (int 1 10000000))
    (price (int 1 10000000))
    (discount_pct (int 0 50)))
  (require (>= price cost) "price_below_cost")
  (require (<= discount_pct 30) "discount_too_high"))

(flow quote_approval
  (states draft sales_pending prod_pending approved sent rejected)
  (start draft)
  (ends sent rejected)
  (effects send_quote)
  (gates sales_approve prod_approve)
  (require_gate send_quote sales_approve)
  (require_gate send_quote prod_approve)
  (require_rule send_quote quote_math)

  (edge draft         sales_pending (action "submit")       (requires_rule quote_math))
  (edge sales_pending prod_pending  (action "sales_ok")     (passes sales_approve))
  (edge sales_pending draft         (action "sales_back")   (max_loops 3))
  (edge sales_pending rejected      (action "sales_reject"))
  (edge prod_pending  approved      (action "prod_ok")      (passes prod_approve))
  (edge prod_pending  draft         (action "prod_back")    (max_loops 3))
  (edge prod_pending  rejected      (action "prod_reject"))
  (edge approved      sent          (action "send")         (effects send_quote)))
