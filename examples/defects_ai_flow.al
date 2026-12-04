; AI 會議摘要的草稿 → 主管核准 → 寄信 流程
; 對應 akashic-works/backend/works/modules/defects/ai/state.py
;   idle → running → awaiting_approval → approved → sent
;   寄信（mail_send）前，必定經過「數字核對」與「主管核准」兩道閘門
(module "defects_ai")

(flow ai_meeting_summary
  (states idle running awaiting_approval approved sent rejected failed)
  (start idle)
  (ends sent rejected failed)
  (effects mail_send)
  (gates human_approve grounding_check)
  (require_gate mail_send human_approve)
  (require_gate mail_send grounding_check)

  (edge idle              running           (action "request"))
  (edge running           awaiting_approval (action "draft_ready") (passes grounding_check))
  (edge running           failed            (action "ai_error"))
  (edge awaiting_approval approved          (action "approve")     (passes human_approve))
  (edge awaiting_approval rejected          (action "reject"))
  (edge rejected          running           (action "redraft")     (max_loops 3))
  (edge approved          sent              (action "send_mail")   (effects mail_send)))
