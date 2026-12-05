module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shabnam Ghasemirad, Christoph Sprenger, Si
   Liu, Luca Multazzu, David Basin, "Pushing the Limit: Verified Performance-Optimal
   Causally-Consistent Database Transactions", arXiv:2411.07049,
   https://arxiv.org/abs/2411.07049. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07049.InvariantDefs
import Papers.arxiv_2411_07049.ReadInvariants
import Papers.arxiv_2411_07049.WriteInvariants

/-!
# Eiger-PORT+ Invariants

Combines the initial-state proof (`InvariantDefs`), read-transaction preservation
(`ReadInvariants`), and write-transaction preservation (`WriteInvariants`) to establish that
`EPPInv` is an invariant of both `EPP` and `EPP_hat`, together with the exported Section 4.4
(`subsubsec:invariants-ep+`) reachability invariants.

## Main results

* `eppInv_step`: `EPPInv` is preserved by every transition of `EPP`.
* `eppInv_invariant`: `EPPInv` is an invariant of `EPP`.
* `eppInv_invariant_ordered`: `EPPInv` is an invariant of `EPP_hat`.
* `epp_ts_chain`: Every reachable state satisfies `gst ≤ lst_map ≤ lst ≤ svr_clock`.
* `epp_views_wf`: Every reachable state has well-formed reconstructed views.
* `epp_views_closed`: Every reachable state satisfies `canCommitTCCv`.
* `epp_ctsOrder_sorted`: Every reachable state has strictly sorted, duplicate-free `ctsOrder`.
-/

public section

namespace Papers.arxiv_2411_07049

open Cslib

universe uK uV uC

variable {Key : Type uK} {Val : Type uV} {ClientID : Type uC}
variable [Fintype Key] [Nonempty Key] [LinearOrder ClientID]

/-- `EPPInv` is preserved by every single transition of `EPP`. -/
theorem eppInv_step (initVal : Key → Val) :
    (epp (ClientID := ClientID) initVal).lts.TrInv (EPPInv initVal) := by
  intro s e s' htr h
  have htr' : eppTr s e s' := (epp_tr initVal s s' e).mp htr
  cases e with
  | skip =>
    have heq : s' = s := (eppTr_skip_iff).mp htr'
    exact heq ▸ h
  | clReadInvoke _ _ _ => exact eppInv_step_clReadInvoke h htr'
  | registerRead _ _ _ _ => exact eppInv_step_registerRead h htr'
  | clRead _ _ _ _ _ _ _ => exact eppInv_step_clRead h htr'
  | clReadDone _ _ _ _ => exact eppInv_step_clReadDone h htr'
  | clWriteInvoke _ _ => exact eppInv_step_clWriteInvoke h htr'
  | prepareWrite _ _ _ _ => exact eppInv_step_prepareWrite h htr'
  | clWriteCommit _ _ _ _ _ _ => exact eppInv_step_clWriteCommit h htr'
  | commitWrite _ _ _ => exact eppInv_step_commitWrite h htr'
  | clWriteDone _ _ => exact eppInv_step_clWriteDone h htr'

/-- `EPPInv` is preserved by every single transition of `EPP_hat`. -/
theorem eppInv_step_ordered (initVal : Key → Val) :
    (eppOrdered (ClientID := ClientID) initVal).lts.TrInv (EPPInv initVal) := by
  intro s e s' htr h
  have htr' := eppTr_of_eppOrderedTr ((eppOrdered_tr initVal s s' e).mp htr)
  exact eppInv_step initVal s e s' ((epp_tr initVal s s' e).mpr htr') h

/-- `EPPInv` is an invariant of `EPP`. -/
theorem eppInv_invariant (initVal : Key → Val) :
    (epp (ClientID := ClientID) initVal).IsInvariant (EPPInv initVal) :=
  TransitionSystem.isInvariant_of_trInv
    (fun s hs => by
      simp only [epp_init, Set.mem_singleton_iff] at hs
      exact hs ▸ eppInv_init initVal)
    (eppInv_step initVal)

/-- `EPPInv` is also an invariant of the restricted model `EPP_hat`. -/
theorem eppInv_invariant_ordered (initVal : Key → Val) :
    (eppOrdered (ClientID := ClientID) initVal).IsInvariant (EPPInv initVal) :=
  TransitionSystem.isInvariant_of_trInv
    (fun s hs => by
      simp only [eppOrdered_init, Set.mem_singleton_iff] at hs
      exact hs ▸ eppInv_init initVal)
    (eppInv_step_ordered initVal)

/-- Non-strict timestamp chain invariant (`gst ≤ lst_map ≤ lst ≤ svr_clock`) on every reachable
state of `EPP` (Section 4.4, `subsubsec:invariants-ep+`). -/
theorem epp_ts_chain (initVal : Key → Val)
    {s : GlobalConf Key Val ClientID} (hs : s ∈ (epp initVal).reach) (cl : ClientID) (k : Key) :
    (s.cls cl).gst ≤ (s.cls cl).lstMap k ∧
    (s.cls cl).lstMap k ≤ (s.svrs k).lst ∧
    (s.svrs k).lst ≤ (s.svrs k).svrClock :=
  ((eppInv_invariant initVal).apply hs).ts_chain cl k

/-- Every reachable state of `EPP` has well-formed reconstructed client views. -/
theorem epp_views_wf (initVal : Key → Val)
    {s : GlobalConf Key Val ClientID} (hs : s ∈ (epp initVal).reach) (cl : ClientID) :
    viewWf (kvsOf initVal s) (viewsOf s cl) :=
  ((eppInv_invariant initVal).apply hs).views_wf cl

/-- Every reachable state of `EPP` has causally closed views (`canCommitTCCv`). -/
theorem epp_views_closed (initVal : Key → Val)
    {s : GlobalConf Key Val ClientID} (hs : s ∈ (epp initVal).reach) (cl : ClientID)
    (fp : Fingerprint Key Val) :
    canCommitTCCv (kvsOf initVal s) (viewsOf s cl) fp :=
  ((eppInv_invariant initVal).apply hs).views_closed cl fp

/-- Every reachable state of `EPP` has strictly sorted, duplicate-free `ctsOrder` lists. -/
theorem epp_ctsOrder_sorted (initVal : Key → Val)
    {s : GlobalConf Key Val ClientID} (hs : s ∈ (epp initVal).reach) (k : Key) :
    (s.ctsOrder k).Pairwise (fun a b => uniqueTSOf s.wtxnCts a < uniqueTSOf s.wtxnCts b) ∧
    (s.ctsOrder k).Nodup :=
  let hinv := (eppInv_invariant initVal).apply hs
  ⟨hinv.ctsOrder_sorted k, hinv.ctsOrder_nodup k⟩

end Papers.arxiv_2411_07049
