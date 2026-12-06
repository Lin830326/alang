; 反例 3：流程安全性問題
;   - shortcut 這條邊跳過 human_approve 直接寄信
;   - rejected → running 的重試沒有 max_loops（無窮迴圈）
;   - orphan 狀態沒有任何邊通往它
(module "bad_flow_bypass")

(flow review_flow
  (states idle running awaiting_approval approved sent rejected orphan)
  (start idle)
  (ends sent)
  (effects mail_send)
  (gates human_approve)
  (require_gate mail_send human_approve)

  (edge idle              running           (action "request"))
  (edge running           awaiting_approval (action "draft_ready"))
  (edge running           sent              (action "shortcut")  (effects mail_send))
  (edge awaiting_approval approved          (action "approve")   (passes human_approve))
  (edge awaiting_approval rejected          (action "reject"))
  (edge rejected          running           (action "redraft"))
  (edge approved          sent              (action "send_mail") (effects mail_send)))
