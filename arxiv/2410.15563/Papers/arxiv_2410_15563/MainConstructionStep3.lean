module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Titov, "Variants of Solovay
   reducibility", arXiv:2410.15563, https://arxiv.org/abs/2410.15563v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15563.MainConstructionStep2

import Mathlib.Computability.Partrec

/-!
# Main Construction Step 3: Monotonized Approximation `\tilde{f}(q, n)` and Claim 3

Formalizes Step 3 of Section 3 (`\tilde{f}(r, n)`) and Claim 3 of Ivan
Titov, *Variants of Solovay reducibility* (`arXiv:2410.15563v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_15563.step2F_nonneg`, `Papers.arxiv_2410_15563.step3FTilde`,
  `Papers.arxiv_2410_15563.partrec_step3FTilde`,
  `Papers.arxiv_2410_15563.step3FTilde_dom_iff`,
  `Papers.arxiv_2410_15563.mem_step3FTilde_iff`,
  `Papers.arxiv_2410_15563.step2F_le_step3FTilde`,
  `Papers.arxiv_2410_15563.step3FTilde_nonneg`.
- `Papers.arxiv_2410_15563.step3FTilde_lt_alpha_add_of_mem_domainDBeta`,
  `Papers.arxiv_2410_15563.step3FTilde_second_arg_lipschitz_tight`,
  `Papers.arxiv_2410_15563.step3FTilde_second_arg_lipschitz`,
  `Papers.arxiv_2410_15563.step3FTilde_first_arg_lipschitz`,
  `Papers.arxiv_2410_15563.step3FTilde_first_arg_abs_sub_le`,
  `Papers.arxiv_2410_15563.step3FTilde_abs_sub_lt`,
  `Papers.arxiv_2410_15563.step3FTilde_solovay_bound`.

## Source correspondence

- `Artikel.tex` (`arXiv:2410.15563v1`, Section 3, L690--717):
  `\tilde{f}` (`step3FTilde`, `partrec_step3FTilde`, `mem_step3FTilde_iff`) and Claim
  `\label{third-claim}` (`(33)`--`(38)`, `\eqref{eq:f-Tilde-f-domains-coincide}`--
  `\eqref{eq:Tilde-f-has-Solovay-property}`: `step3FTilde_dom_iff`, `step2F_le_step3FTilde`,
  `step3FTilde_lt_alpha_add_of_mem_domainDBeta`, `step3FTilde_second_arg_lipschitz`,
  `step3FTilde_first_arg_lipschitz`, `step3FTilde_solovay_bound`).

## Formalization Notes

- In `arXiv:2410.15563v1`, Claim 3 `\eqref{eq:Tilde-L-second-argument}` (`(36)`, `Artikel.tex`
  L709) writes $(q, m) \in \mathrm{dom}(f)$ with $m < n$ where $(q, n) \in \mathrm{dom}(f)$ is
  needed (matching `\eqref{eq:L-second-argument}` `(30)`); $(q, m) \in \mathrm{dom}(f)$ alone
  does not imply $(q, n) \in \mathrm{dom}(\tilde{f})$
  (`counterexample_step3FTilde_second_arg_dom_m`). As in Claim 2 `(29)` and `(31)`, $p < q$ in
  `\eqref{eq:Tilde-L-first-argument}` (`(37)`) implicitly means $0 \le p < q$.
-/

@[expose] public section
open scoped Topology
namespace Papers.arxiv_2410_15563
open Computability

section Step2DomainAndSignHelpers
/-- Every input `(r, n)` in the domain of `chainP q` satisfies `0 ≤ r`. -/
theorem nonneg_of_chainP_dom {q : ℕ → ℚ} {r : ℚ} {n : ℕ} (hdom : (chainP q r n).Dom) :
    0 ≤ r := by
  have hP := isValidChainAtStage_chainStopStage (chainP_dom_iff.mp hdom)
  exact (hP.bounds (List.mem_of_mem_head? hP.2.1)).2
/-- Every input `(r, n)` in the domain of `step2F g q K` satisfies `0 ≤ r`. -/
theorem nonneg_of_step2F_dom {g : ℚ →. ℚ} {q : ℕ → ℚ} {K : ℕ} {r : ℚ} {n : ℕ}
    (hdom : (step2F g q K r n).Dom) : 0 ≤ r :=
  nonneg_of_chainP_dom (step2F_dom_iff_chainP_dom.mp hdom)
/-- Every output value of `step2F g q K r n` is nonnegative. -/
theorem step2F_nonneg {g : ℚ →. ℚ} {α β : ℝ} (hg : IsQTranslationFun g β α)
    {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q) {K : ℕ} {r : ℚ} {n : ℕ} :
    ∀ v ∈ step2F g q K r n, 0 ≤ v := fun v hv ↦ by
  obtain ⟨_, i, _, _, hqi_r, hv_eq⟩ := exists_eq_of_mem_step2F hv
  linarith [(gTildeAtIdx_bounds hg hq i).1,
    mul_nonneg (show (0 : ℚ) ≤ (2 : ℚ) ^ K by positivity) (sub_nonneg.mpr hqi_r)]
end Step2DomainAndSignHelpers

section Step3FoldHelpers
private lemma computable_ratMax_step3 : Computable₂ (Max.max : ℚ → ℚ → ℚ) :=
  Computable₂.mk <| (Computable.cond
    (computable_ratLe_bool.comp Computable.fst Computable.snd)
    Computable.snd Computable.fst).of_eq fun p ↦ by
      by_cases h : p.1 ≤ p.2 <;> simp [h, le_of_not_ge]
private noncomputable def partFoldMax (step : ℚ →. ℚ) (P : List ℚ) (init : Part ℚ) : Part ℚ :=
  P.foldl (fun acc q' ↦ acc.bind fun m ↦ (step q').map (Max.max m)) init
private lemma partFoldMax_dom_iff (step : ℚ →. ℚ) (P : List ℚ) (init : Part ℚ) :
    (partFoldMax step P init).Dom ↔ init.Dom ∧ ∀ q' ∈ P, (step q').Dom := by
  induction P generalizing init with
  | nil => simp [partFoldMax]
  | cons a tl ih =>
    simp only [partFoldMax, List.foldl_cons, List.mem_cons, forall_eq_or_imp] at ih ⊢
    have hbind : (init.bind fun m ↦ (step a).map (Max.max m)).Dom ↔ init.Dom ∧ (step a).Dom := by
      simp only [Part.dom_iff_mem, Part.mem_bind_iff, Part.mem_map_iff]
      exact ⟨fun ⟨_, ⟨m, hm, v, hv, _⟩⟩ ↦ ⟨⟨m, hm⟩, ⟨v, hv⟩⟩,
        fun ⟨⟨m, hm⟩, ⟨v, hv⟩⟩ ↦ ⟨Max.max m v, ⟨m, hm, v, hv, rfl⟩⟩⟩
    rw [ih, hbind, and_assoc]
private lemma partFoldMax_spec (step : ℚ →. ℚ) (P : List ℚ) {init : Part ℚ} {m₀ : ℚ}
    (hm₀ : m₀ ∈ init) (hP : ∀ q' ∈ P, (step q').Dom) :
    ∃ v ∈ partFoldMax step P init,
      m₀ ≤ v ∧ (∀ q' ∈ P, ∀ fq' ∈ step q', fq' ≤ v) ∧
      (v = m₀ ∨ ∃ q' ∈ P, v ∈ step q') := by
  induction P generalizing init m₀ with
  | nil => exact ⟨m₀, hm₀, le_rfl, fun _ hq' ↦ by simp at hq', Or.inl rfl⟩
  | cons a tl ih =>
    obtain ⟨va, hva⟩ := Part.dom_iff_mem.mp (hP a List.mem_cons_self)
    have hnext : Max.max m₀ va ∈ init.bind fun m ↦ (step a).map (Max.max m) :=
      Part.mem_bind_iff.mpr ⟨m₀, hm₀, Part.mem_map (Max.max m₀) hva⟩
    obtain ⟨v, hv_mem, hv_ge, hv_tl, hv_att⟩ :=
      ih hnext fun q' hq' ↦ hP q' (List.mem_cons_of_mem a hq')
    refine ⟨v, hv_mem, (le_max_left _ _).trans hv_ge, fun q' hq' fq' hfq' ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hq' with rfl | htl
      · rw [Part.mem_unique hfq' hva]; exact (le_max_right _ _).trans hv_ge
      · exact hv_tl q' htl fq' hfq'
    · rcases hv_att with rfl | ⟨q', hq', hvq'⟩
      · exact (le_total m₀ va).elim
          (fun hle ↦ Or.inr ⟨a, List.mem_cons_self, (max_eq_right hle).symm ▸ hva⟩)
          fun hle ↦ Or.inl (max_eq_left hle)
      · exact Or.inr ⟨q', List.mem_cons_of_mem a hq', hvq'⟩
private noncomputable def foldStepState (step : ℚ →. ℚ) (s : ℚ × List ℚ) : Part (ℚ × List ℚ) :=
  Option.casesOn s.2.head? (Part.some (s.1, [])) fun q' ↦
    (step q').map fun v ↦ (Max.max s.1 v, s.2.tail)
private noncomputable def foldIterState (step : ℚ →. ℚ) (u : Part (ℚ × List ℚ)) :
    ℕ → Part (ℚ × List ℚ) :=
  fun k ↦ Nat.rec u (fun _ IH ↦ IH.bind (foldStepState step)) k
private lemma foldIterState_succ_shift (step : ℚ →. ℚ) (k : ℕ) (u : Part (ℚ × List ℚ)) :
    foldIterState step u (k + 1) = foldIterState step (u.bind (foldStepState step)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (foldIterState step u (k + 1)).bind (foldStepState step) =
      (foldIterState step (u.bind (foldStepState step)) k).bind (foldStepState step)
    rw [ih]
private lemma bind_map_foldStepState (step : ℚ →. ℚ) (init : Part ℚ) (q' : ℚ) (tl : List ℚ) :
    (init.map (·, q' :: tl)).bind (foldStepState step) =
      (init.bind fun m ↦ (step q').map (Max.max m)).map (·, tl) := by
  ext s; constructor
  · rw [Part.mem_bind_iff]; rintro ⟨_, hp, hs⟩
    rw [Part.mem_map_iff] at hp; obtain ⟨m, hm, rfl⟩ := hp
    change s ∈ (step q').map fun v ↦ (Max.max m v, tl) at hs
    rw [Part.mem_map_iff] at hs; obtain ⟨v, hv, rfl⟩ := hs
    exact Part.mem_map _ (Part.mem_bind_iff.mpr ⟨m, hm, Part.mem_map _ hv⟩)
  · rw [Part.mem_map_iff]; rintro ⟨_, hw, rfl⟩
    rw [Part.mem_bind_iff] at hw; obtain ⟨m, hm, hv_map⟩ := hw
    rw [Part.mem_map_iff] at hv_map; obtain ⟨v, hv, rfl⟩ := hv_map
    exact Part.mem_bind_iff.mpr ⟨(m, q' :: tl), Part.mem_map _ hm, Part.mem_map _ hv⟩
private lemma foldIterState_length_eq (step : ℚ →. ℚ) (P : List ℚ) (init : Part ℚ) :
    (foldIterState step (init.map (·, P)) P.length).map Prod.fst = partFoldMax step P init := by
  induction P generalizing init with
  | nil => ext x; simp [foldIterState, partFoldMax]
  | cons q' tl ih =>
    rw [List.length_cons, foldIterState_succ_shift, bind_map_foldStepState]
    exact ih (init.bind fun m ↦ (step q').map (Max.max m))
private lemma pow_two_mul_neg_rat (K n : ℕ) :
    (2 : ℚ) ^ K * (2 : ℚ) ^ (-(n : ℤ)) = (2 : ℚ) ^ (-((n : ℤ) - (K : ℤ))) := by
  rw [← zpow_natCast (2 : ℚ) K, ← zpow_add₀ (by norm_num)]; congr 1; omega
private lemma pow_two_add_self_real (K m : ℕ) :
    (2 : ℝ) ^ (-((m : ℤ) - (K : ℤ))) + (2 : ℝ) ^ (-((m : ℤ) - (K : ℤ))) =
      (2 : ℝ) ^ (-((m : ℤ) - (K : ℤ) - 1)) := by
  rw [← two_mul, show (2 : ℝ) * (2 : ℝ) ^ (-((m : ℤ) - (K : ℤ))) =
      (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-((m : ℤ) - (K : ℤ))) by rw [zpow_one],
    ← zpow_add₀ (by norm_num)]; congr 1; omega
end Step3FoldHelpers

section Step3Definition
/-- Step-3 partial function
$\tilde{f}(r, n) = \max(\{f(q', n) : q' \in P(r, n)\} \cup \{f(r, n)\})$. -/
noncomputable def step3FTilde (g : ℚ →. ℚ) (q : ℕ → ℚ) (K : ℕ) (r : ℚ) (n : ℕ) : Part ℚ :=
  (chainP q r n).bind fun P ↦
    (step2F g q K r n).bind fun fr ↦
      P.foldl (fun acc q' ↦ acc.bind fun m ↦ (step2F g q K q' n).map (Max.max m))
        (Part.some fr)
/-- Definitional equality for `step3FTilde`. -/
theorem step3FTilde_def (g : ℚ →. ℚ) (q : ℕ → ℚ) (K : ℕ) (r : ℚ) (n : ℕ) :
    step3FTilde g q K r n =
      (chainP q r n).bind fun P ↦
        (step2F g q K r n).bind fun fr ↦
          P.foldl (fun acc q' ↦ acc.bind fun m ↦ (step2F g q K q' n).map (Max.max m))
            (Part.some fr) := rfl
private lemma step3FTilde_eq_bind_partFoldMax (g : ℚ →. ℚ) (q : ℕ → ℚ) (K : ℕ) (r : ℚ) (n : ℕ) :
    step3FTilde g q K r n =
      (chainP q r n).bind fun P ↦
        (step2F g q K r n).bind fun fr ↦
          partFoldMax (fun q' ↦ step2F g q K q' n) P (Part.some fr) := rfl
open Computable in
/-- `step3FTilde g q K` is partially computable (`Partrec₂`). -/
theorem partrec_step3FTilde {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hg : Partrec g) (hq : IsSolovayDomEnum g q) (K : ℕ) :
    Partrec₂ (step3FTilde g q K) := by
  let stepF := step2F g q K
  have hstepF : Partrec₂ stepF := partrec_step2F hg hq K
  have hchain : Partrec fun rn : ℚ × ℕ ↦ chainP q rn.1 rn.2 :=
    (partrec_chainP hq.computable).comp fst snd
  have hf_rn : Partrec fun rn : ℚ × ℕ ↦ stepF rn.1 rn.2 := hstepF.comp fst snd
  let Ctx := ((ℚ × ℕ) × List ℚ) × ℚ
  let St := ℚ × List ℚ
  have ho : Computable fun cs : Ctx × (ℕ × St) ↦ cs.2.2.2.head? :=
    Primrec.list_head?.to_comp.comp (snd.comp (snd.comp snd))
  have hnone : Computable fun cs : Ctx × (ℕ × St) ↦ (cs.2.2.1, ([] : List ℚ)) :=
    (fst.comp (snd.comp snd)).pair (const [])
  have hsome_f : Partrec fun csq : (Ctx × (ℕ × St)) × ℚ ↦ stepF csq.2 csq.1.1.1.1.2 :=
    hstepF.comp snd (snd.comp (fst.comp (fst.comp (fst.comp fst))))
  have hsome_map : Computable₂ fun (csq : (Ctx × (ℕ × St)) × ℚ) (v : ℚ) ↦
      (Max.max csq.1.2.2.1 v, csq.1.2.2.2.tail) :=
    ((computable_ratMax_step3.comp (fst.comp (snd.comp (snd.comp (fst.comp fst)))) snd).pair
      (Primrec.list_tail.to_comp.comp (snd.comp (snd.comp (snd.comp (fst.comp fst)))))).to₂
  have hstep_rec : Partrec₂ fun (c : Ctx) (ys : ℕ × St) ↦
      foldStepState (fun q' ↦ stepF q' c.1.1.2) ys.2 :=
    (Partrec.optionCasesOn_right ho hnone (hsome_f.map hsome_map).to₂).to₂
  have hiter : Partrec fun c : Ctx ↦
      (foldIterState (fun q' ↦ stepF q' c.1.1.2) (Part.some (c.2, c.1.2)) c.1.2.length).map
        Prod.fst :=
    (Partrec.nat_rec (list_length.comp (snd.comp fst))
      (snd.pair (snd.comp fst)).partrec hstep_rec).map (fst.comp snd).to₂
  have hfold : Partrec fun c : Ctx ↦
      partFoldMax (fun q' ↦ stepF q' c.1.1.2) c.1.2 (Part.some c.2) :=
    hiter.of_eq fun c ↦ by
      rw [← Part.map_some (·, c.1.2) c.2]
      exact foldIterState_length_eq (fun q' ↦ stepF q' c.1.1.2) c.1.2 (Part.some c.2)
  exact (hchain.bind ((hf_rn.comp fst).bind hfold.to₂).to₂).to₂
/-- Every input `(r, n)` in the domain of `step3FTilde g q K` satisfies `0 ≤ r`. -/
theorem nonneg_of_step3FTilde_dom {g : ℚ →. ℚ} {q : ℕ → ℚ} {K : ℕ} {r : ℚ} {n : ℕ}
    (hdom : (step3FTilde g q K r n).Dom) : 0 ≤ r := by
  obtain ⟨_, hmem⟩ := Part.dom_iff_mem.mp hdom
  rw [step3FTilde_eq_bind_partFoldMax, Part.mem_bind_iff] at hmem
  obtain ⟨_, hP, _⟩ := hmem; exact nonneg_of_chainP_dom hP.fst
end Step3Definition

section Claim3
/-- Domain coincidence $\mathrm{dom}(\tilde{f}) = \mathrm{dom}(f)$. -/
theorem step3FTilde_dom_iff {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) (K : ℕ) (r : ℚ) (n : ℕ) :
    (step3FTilde g q K r n).Dom ↔ (step2F g q K r n).Dom := by
  refine ⟨fun hdom ↦ ?_, fun hdom ↦ ?_⟩
  · obtain ⟨_, hmem⟩ := Part.dom_iff_mem.mp hdom
    rw [step3FTilde_eq_bind_partFoldMax, Part.mem_bind_iff] at hmem
    obtain ⟨_, _, hmem₂⟩ := hmem; rw [Part.mem_bind_iff] at hmem₂
    obtain ⟨_, hfr, _⟩ := hmem₂; exact hfr.fst
  · have hcs : chainSearchDom q r n := step2F_dom_iff.mp hdom
    have hP_valid := isValidChainAtStage_chainStopStage hcs
    obtain ⟨fr, hfr⟩ := Part.dom_iff_mem.mp hdom
    have hq'_dom : ∀ q' ∈ stageChainCandidates q r (chainStopStage q r n hcs),
        (step2F g q K q' n).Dom := fun q' hq' ↦
      (step2F_first_arg_lipschitz_of_le hq hdom (hP_valid.bounds hq').1 (hP_valid.bounds hq').2).1
    obtain ⟨vt, hvt, _⟩ := partFoldMax_spec (fun q' ↦ step2F g q K q' n) _
      (Part.mem_some fr) hq'_dom
    exact Part.dom_iff_mem.mpr ⟨vt, Part.mem_bind_iff.mpr
      ⟨_, chainP_mem_of_chainSearchDom hcs, Part.mem_bind_iff.mpr ⟨fr, hfr, hvt⟩⟩⟩
/-- Domain of `step3FTilde` on $D_b$: for every $(r, n) \in D_b$, $\tilde{f}(r, n)\downarrow$. -/
theorem step3FTilde_dom_of_mem_domainDb {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    (K : ℕ) {r : ℚ} {n : ℕ} (hrn : (r, n) ∈ domainDb g) :
    (step3FTilde g q K r n).Dom :=
  (step3FTilde_dom_iff hq K r n).mpr (step2F_dom_of_mem_domainDb hβ hg hq K hrn).2
/-- Domain of `step3FTilde` on $[0, b) \times \mathbb{N}$. -/
theorem step3FTilde_dom_of_lt_maxDomThreshold {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    (K : ℕ) {r : ℚ} (hr0 : 0 ≤ r) (hrb : (r : ℝ) < maxDomThreshold g) (n : ℕ) :
    (step3FTilde g q K r n).Dom :=
  (step3FTilde_dom_iff hq K r n).mpr (step2F_dom_of_lt_maxDomThreshold hβ hg hq K hr0 hrb n).2
private lemma unpack_mem_step3FTilde {g : ℚ →. ℚ} {q : ℕ → ℚ} {K : ℕ} {r : ℚ} {n : ℕ}
    {vt : ℚ} (hvt : vt ∈ step3FTilde g q K r n) :
    ∃ P ∈ chainP q r n, ∃ fr ∈ step2F g q K r n,
      fr ≤ vt ∧ (∀ q' ∈ P, ∀ fq' ∈ step2F g q K q' n, fq' ≤ vt) ∧
      (vt = fr ∨ ∃ q' ∈ P, vt ∈ step2F g q K q' n) := by
  rw [step3FTilde_eq_bind_partFoldMax, Part.mem_bind_iff] at hvt
  obtain ⟨P, hP, hbind⟩ := hvt; rw [Part.mem_bind_iff] at hbind
  obtain ⟨fr, hfr, hfold⟩ := hbind
  have hdom_all : ∀ q' ∈ P, (step2F g q K q' n).Dom :=
    ((partFoldMax_dom_iff (fun q' ↦ step2F g q K q' n) P (Part.some fr)).mp hfold.fst).2
  obtain ⟨v, hv_mem, hv_spec⟩ :=
    partFoldMax_spec (fun q' ↦ step2F g q K q' n) P (Part.mem_some fr) hdom_all
  rw [Part.mem_unique hfold hv_mem]; exact ⟨P, hP, fr, hfr, hv_spec⟩
/-- Pointwise domination $\tilde{f}(r, n) \ge f(r, n)$ on $\mathrm{dom}(\tilde{f})$. -/
theorem step2F_le_step3FTilde {g : ℚ →. ℚ} {q : ℕ → ℚ} {K : ℕ} {r : ℚ} {n : ℕ} :
    ∀ vr ∈ step2F g q K r n, ∀ vt ∈ step3FTilde g q K r n, vr ≤ vt := fun _ hvr _ hvt ↦ by
  obtain ⟨_, _, fr, hfr, hle, _, _⟩ := unpack_mem_step3FTilde hvt
  rwa [Part.mem_unique hvr hfr]
/-- Every chain point $u \in P(r, n)$ satisfies $f(u, n) \le \tilde{f}(r, n)$. -/
theorem step2F_le_step3FTilde_of_mem_chainP {g : ℚ →. ℚ} {q : ℕ → ℚ} {K : ℕ}
    {r u : ℚ} {n : ℕ} {P : List ℚ} (hP : P ∈ chainP q r n) (hu : u ∈ P) :
    ∀ vu ∈ step2F g q K u n, ∀ vt ∈ step3FTilde g q K r n, vu ≤ vt := fun vu hvu _ hvt ↦ by
  obtain ⟨P', hP', _, _, _, hP'_le, _⟩ := unpack_mem_step3FTilde hvt
  rw [Part.mem_unique hP hP'] at hu; exact hP'_le u hu vu hvu
/-- Every value $\mathrm{vt} \in \tilde{f}(r, n)$ equals $f(u, n)$ at some $u \in P(r, n) \cup
\{r\}$ with $0 \le u \le r$. -/
theorem exists_mem_step2F_of_mem_step3FTilde {g : ℚ →. ℚ} {q : ℕ → ℚ} {K : ℕ}
    {r : ℚ} {n : ℕ} {vt : ℚ} (hvt : vt ∈ step3FTilde g q K r n) :
    ∃ P ∈ chainP q r n, ∃ u : ℚ,
      (u = r ∨ u ∈ P) ∧ 0 ≤ u ∧ u ≤ r ∧ vt ∈ step2F g q K u n := by
  obtain ⟨P, hP, fr, hfr, _, _, hatt⟩ := unpack_mem_step3FTilde hvt
  obtain ⟨hcs, rfl⟩ := mem_chainP_iff.mp hP
  have hvalid := isValidChainAtStage_chainStopStage hcs
  rcases hatt with rfl | ⟨u, huP, hvu⟩
  · exact ⟨_, hP, r, Or.inl rfl, nonneg_of_step2F_dom hfr.fst, le_rfl, hfr⟩
  · exact ⟨_, hP, u, Or.inr huP, (hvalid.bounds huP).1, (hvalid.bounds huP).2, hvu⟩
private lemma step2F_sub_step3FTilde_lt {g : ℚ →. ℚ} {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    {K : ℕ} {r u : ℚ} {k : ℕ} {vu vt : ℚ} (hdom_r : (step2F g q K r k).Dom)
    (hvt : vt ∈ step3FTilde g q K r k) (hu0 : 0 ≤ u) (hur : u ≤ r) (hvu : vu ∈ step2F g q K u k) :
    vu - vt < (2 : ℚ) ^ (-((k : ℤ) - (K : ℤ))) := by
  have hcs : chainSearchDom q r k := step2F_dom_iff.mp hdom_r
  have hP_mem := chainP_mem_of_chainSearchDom hcs
  have hP_valid := isValidChainAtStage_chainStopStage hcs
  obtain ⟨p, hp_mem, hp_le_u, hu_sub_p⟩ := hP_valid.exists_le_sub_lt hu0 hur
  obtain ⟨hdom_p, hlip_pu⟩ :=
    step2F_first_arg_lipschitz_of_le hq hvu.fst (hP_valid.bounds hp_mem).1 hp_le_u
  obtain ⟨fp, hfp⟩ := Part.dom_iff_mem.mp hdom_p
  have hfp_le : fp ≤ vt := step2F_le_step3FTilde_of_mem_chainP hP_mem hp_mem fp hfp vt hvt
  have hmul : (2 : ℚ) ^ K * (u - p) < (2 : ℚ) ^ K * (2 : ℚ) ^ (-(k : ℤ)) :=
    mul_lt_mul_of_pos_left hu_sub_p (by positivity)
  linarith [hlip_pu fp hfp vu hvu, pow_two_mul_neg_rat K k]
/-- Value characterization of `step3FTilde g q K r n` as the maximum of `step2F` over
`P(r, n) ∪ {r}`. -/
theorem mem_step3FTilde_iff {g : ℚ →. ℚ} {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    {K : ℕ} {r : ℚ} {n : ℕ} {v : ℚ} :
    v ∈ step3FTilde g q K r n ↔
      ∃ P ∈ chainP q r n, ∃ fr ∈ step2F g q K r n,
        (fr ≤ v ∧ ∀ q' ∈ P, ∀ fq' ∈ step2F g q K q' n, fq' ≤ v) ∧
        (v = fr ∨ ∃ q' ∈ P, v ∈ step2F g q K q' n) := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · obtain ⟨P, hP, fr, hfr, hfr_le, hP_le, hatt⟩ := unpack_mem_step3FTilde hv
    exact ⟨P, hP, fr, hfr, ⟨hfr_le, hP_le⟩, hatt⟩
  · rintro ⟨P, hP, fr, hfr, ⟨hfr_le, hP_le⟩, hatt⟩
    obtain ⟨vt, hvt⟩ := Part.dom_iff_mem.mp ((step3FTilde_dom_iff hq K r n).mpr hfr.fst)
    obtain ⟨P', hP', fr', hfr', hfr'_vt, hP'_vt, hatt_vt⟩ := unpack_mem_step3FTilde hvt
    rw [← Part.mem_unique hP hP'] at hP'_vt hatt_vt
    rw [← Part.mem_unique hfr hfr'] at hfr'_vt hatt_vt
    have hv_le_vt : v ≤ vt := hatt.elim (fun h ↦ h ▸ hfr'_vt)
      fun ⟨q', hq', hvq'⟩ ↦ hP'_vt q' hq' v hvq'
    have hvt_le_v : vt ≤ v := hatt_vt.elim (fun h ↦ h ▸ hfr_le)
      fun ⟨q', hq', hvtq'⟩ ↦ hP_le q' hq' vt hvtq'
    rwa [le_antisymm hv_le_vt hvt_le_v]
/-- Nonnegativity of `step3FTilde`: every output value of $\tilde{f}(r, n)$ is $\ge 0$. -/
theorem step3FTilde_nonneg {g : ℚ →. ℚ} {α β : ℝ} (hg : IsQTranslationFun g β α)
    {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q) {K : ℕ} {r : ℚ} {n : ℕ} :
    ∀ vt ∈ step3FTilde g q K r n, 0 ≤ vt := fun vt hvt ↦ by
  obtain ⟨_, _, _, _, _, _, hvu⟩ := exists_mem_step2F_of_mem_step3FTilde hvt
  exact step2F_nonneg hg hq vt hvu
/-- Upper bound $\tilde{f}(r, n)\downarrow < \alpha + 2^{-(n - K - 1)}$ for all
$(r, n) \in D_\beta$. -/
theorem step3FTilde_lt_alpha_add_of_mem_domainDBeta {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    (K : ℕ) {r : ℚ} {n : ℕ} (hrn : (r, n) ∈ domainDBeta β) :
    (step3FTilde g q K r n).Dom ∧
      ∀ vt ∈ step3FTilde g q K r n, (vt : ℝ) < α + (2 : ℝ) ^ (-((n : ℤ) - (K : ℤ) - 1)) := by
  refine ⟨(step3FTilde_dom_iff hq K r n).mpr
    (step2F_lt_alpha_add_of_mem_domainDBeta hβ hg hq K hrn).1, fun vt hvt ↦ ?_⟩
  obtain ⟨_, _, u, _, hu0, hur, hvu⟩ := exists_mem_step2F_of_mem_step3FTilde hvt
  exact (step2F_lt_alpha_add_of_mem_domainDBeta hβ hg hq K
    ⟨hu0, (Rat.cast_le (K := ℝ).mpr hur).trans_lt hrn.2⟩).2 vt hvu
/-- Tight second-argument Cauchy bound: for $(r, n) \in \mathrm{dom}(f)$ and $m < n$,
$\tilde{f}(r, m)\downarrow$ and $|\tilde{f}(r, n) - \tilde{f}(r, m)| < 2^{-(m - K)}$. -/
theorem step3FTilde_second_arg_lipschitz_tight {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) {K : ℕ} {r : ℚ} {m n : ℕ}
    (hdom_n : (step2F g q K r n).Dom) (hmn : m < n) :
    (step3FTilde g q K r m).Dom ∧
      ∀ vm ∈ step3FTilde g q K r m, ∀ vn ∈ step3FTilde g q K r n,
        |(vn : ℝ) - (vm : ℝ)| < (2 : ℝ) ^ (-((m : ℤ) - (K : ℤ))) := by
  obtain ⟨_, hdom_m, hsub_P, _⟩ := step2F_second_arg_lipschitz hdom_n hmn
  refine ⟨(step3FTilde_dom_iff hq K r m).mpr hdom_m,
    fun vm hvm vn hvn ↦ abs_sub_lt_iff.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨_, _, u, _, hu0, hur, hvnu⟩ := exists_mem_step2F_of_mem_step3FTilde hvn
    obtain ⟨_, hdom_um, _, hlip_u⟩ := step2F_second_arg_lipschitz hvnu.fst hmn
    obtain ⟨fum, hfum⟩ := Part.dom_iff_mem.mp hdom_um
    have hvn_le_fum : vn ≤ fum := sub_nonneg.mp (hlip_u fum hfum vn hvnu).1
    have hrat : vn - vm < (2 : ℚ) ^ (-((m : ℤ) - (K : ℤ))) := by
      linarith [step2F_sub_step3FTilde_lt hq hdom_m hvm hu0 hur hfum]
    have hc := Rat.cast_lt (K := ℝ).mpr hrat; push_cast at hc; exact hc
  · obtain ⟨Pm, hPm, u, hu_or, hu0, hur, hvmu⟩ := exists_mem_step2F_of_mem_step3FTilde hvm
    have hdom_un : (step2F g q K u n).Dom :=
      (step2F_first_arg_lipschitz_of_le hq hdom_n hu0 hur).1
    obtain ⟨fun_val, hfun⟩ := Part.dom_iff_mem.mp hdom_un
    have hfun_le_vn : fun_val ≤ vn := by
      rcases hu_or with rfl | huPm
      · exact step2F_le_step3FTilde fun_val hfun vn hvn
      · obtain ⟨Pn, hPn⟩ := Part.dom_iff_mem.mp (step2F_dom_iff_chainP_dom.mp hdom_n)
        exact step2F_le_step3FTilde_of_mem_chainP hPn (hsub_P Pm hPm Pn hPn u huPm)
          fun_val hfun vn hvn
    have hvm_sub : ((vm : ℝ) - (fun_val : ℝ)) < (2 : ℝ) ^ (-((m : ℤ) - (K : ℤ))) :=
      ((step2F_second_arg_lipschitz hdom_un hmn).2.2.2 vm hvmu fun_val hfun).2
    linarith [show (fun_val : ℝ) ≤ (vn : ℝ) from Rat.cast_le.mpr hfun_le_vn]
/-- Second-argument Cauchy bound: for $(r, n) \in \mathrm{dom}(f)$ and $m < n$,
$\tilde{f}(r, m)\downarrow$ and $|\tilde{f}(r, n) - \tilde{f}(r, m)| < 2^{-(m - K - 1)}$. -/
theorem step3FTilde_second_arg_lipschitz {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) {K : ℕ} {r : ℚ} {m n : ℕ}
    (hdom_n : (step2F g q K r n).Dom) (hmn : m < n) :
    (step3FTilde g q K r m).Dom ∧
      ∀ vm ∈ step3FTilde g q K r m, ∀ vn ∈ step3FTilde g q K r n,
        |(vn : ℝ) - (vm : ℝ)| < (2 : ℝ) ^ (-((m : ℤ) - (K : ℤ) - 1)) := by
  obtain ⟨hdom_m, hbd⟩ := step3FTilde_second_arg_lipschitz_tight hq hdom_n hmn
  exact ⟨hdom_m, fun vm hvm vn hvn ↦
    (hbd vm hvm vn hvn).trans (zpow_lt_zpow_right₀ (by norm_num) (by omega))⟩
/-- Counterexample showing that for $\alpha = 1/2 \in (0, 1)$, non-left-c.e. $\beta \in (0, 1/2)$,
and $r = 3/4 \in \mathbb{Q} \cap [0, 1)$, $(r, 0) \in \mathrm{dom}(f) = \mathrm{dom}(\tilde{f})$
does not imply $(r, 2) \in \mathrm{dom}(\tilde{f})$. -/
theorem counterexample_step3FTilde_second_arg_dom_m :
    ∃ (g : ℚ →. ℚ) (α β c : ℝ) (q : ℕ → ℚ) (K m n : ℕ) (r : ℚ),
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ ¬ IsLeftComputableReal β ∧
      SolovayReducibleVia g α β ∧ IsQTranslationFun g β α ∧
      (∀ p ∈ leftCut β, ∀ s ∈ g p, α - (s : ℝ) < c * (β - (p : ℝ))) ∧
      IsSolovayDomEnum g q ∧ 1 < K ∧ c < ((2 : ℚ) ^ K : ℝ) ∧
      0 ≤ r ∧ r < 1 ∧ m < n ∧ (step2F g q K r m).Dom ∧ (step3FTilde g q K r m).Dom ∧
      ¬ (step2F g q K r n).Dom ∧ ¬ (step3FTilde g q K r n).Dom := by
  obtain ⟨g, β, c, hβ0, hβ_half, hβ_not_lce, hg, hc, hdom_half⟩ :=
    exists_nonleftce_solovay_on_half
  obtain ⟨q, hq⟩ := exists_isSolovayDomEnum hβ0 hg
  obtain ⟨k, hk⟩ := exists_nat_gt c
  let K : ℕ := k + 2
  have hc_lt_d : c < ((2 : ℚ) ^ K : ℝ) := by
    have hnat : k < 2 ^ K := (Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
      (by omega : k + 1 ≤ K)).trans (Nat.lt_two_pow_self (n := K))
    push_cast; exact hk.trans (by exact_mod_cast hnat)
  have hb_pos : 0 < maxDomThreshold g :=
    hβ0.trans_le (le_maxDomThreshold_of_isQTranslationFun hg)
  have hdom0 : (step2F g q K (3 / 4) 0).Dom :=
    (step2F_dom_of_mem_domainDb hβ0 hg hq K
      ⟨by norm_num, by push_cast; norm_num; linarith⟩).2
  have hnot_dom2 : ¬ (step2F g q K (3 / 4) 2).Dom := fun hdom2 ↦ by
    have hcs := step2F_dom_iff.mp hdom2
    have hP := isValidChainAtStage_chainStopStage hcs
    let p := (stageChainCandidates q (3 / 4) (chainStopStage q (3 / 4) 2 hcs)).getLast hP.1
    obtain ⟨i, _, hqi⟩ := hP.2.2.2.1 p (List.getLast_mem hP.1)
    have hp_lt_half : p < 1 / 2 := hqi ▸ hdom_half (q i) _ (gAtIdx_mem hq (n := i))
    have hgap : (3 / 4 : ℚ) - p < (2 : ℚ) ^ (-(2 : ℤ)) :=
      (hP.2.2.2.2.2 p (Option.mem_def.mpr (List.getLast?_eq_some_getLast hP.1))).2
    have hpow2 : (2 : ℚ) ^ (-(2 : ℤ)) = 1 / 4 := by norm_num
    linarith
  exact ⟨g, 1 / 2, β, c, q, K, 0, 2, 3 / 4, by norm_num, by norm_num, hβ0, by linarith,
    hβ_not_lce, ⟨hg, c, hc⟩, hg, hc, hq, by omega, hc_lt_d, by norm_num, by norm_num,
    by omega, hdom0, (step3FTilde_dom_iff hq K (3 / 4) 0).mpr hdom0, hnot_dom2,
    fun h ↦ hnot_dom2 ((step3FTilde_dom_iff hq K (3 / 4) 2).mp h)⟩
/-- Non-strict-order first-argument Lipschitz bound: for $(r_2, n) \in \mathrm{dom}(f)$ and
$0 \le r_1 \le r_2$, $\tilde{f}(r_1, n)\downarrow$ and
$|\tilde{f}(r_2, n) - \tilde{f}(r_1, n)| < 2^{-(n - K)} + 2^K |r_2 - r_1|$. -/
theorem step3FTilde_first_arg_lipschitz_of_le {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) {K : ℕ} {r₁ r₂ : ℚ} {n : ℕ}
    (hdom₂ : (step2F g q K r₂ n).Dom) (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    (step3FTilde g q K r₁ n).Dom ∧
      ∀ v₁ ∈ step3FTilde g q K r₁ n, ∀ v₂ ∈ step3FTilde g q K r₂ n,
        |(v₂ : ℝ) - (v₁ : ℝ)| <
          (2 : ℝ) ^ (-((n : ℤ) - (K : ℤ))) + (2 : ℝ) ^ K * |(r₂ : ℝ) - (r₁ : ℝ)| := by
  have hdom₁ : (step2F g q K r₁ n).Dom := (step2F_first_arg_lipschitz_of_le hq hdom₂ hr₁ hle).1
  refine ⟨(step3FTilde_dom_iff hq K r₁ n).mpr hdom₁, fun v₁ hv₁ v₂ hv₂ ↦ ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (Rat.cast_le.mpr hle)), abs_sub_lt_iff]
  have hnonneg_r : 0 ≤ (2 : ℚ) ^ K * (r₂ - r₁) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hle)
  refine ⟨?_, ?_⟩
  · obtain ⟨_, _, u, _, hu0, hur₂, hv₂u⟩ := exists_mem_step2F_of_mem_step3FTilde hv₂
    have hrat : v₂ - v₁ < (2 : ℚ) ^ (-((n : ℤ) - (K : ℤ))) + (2 : ℚ) ^ K * (r₂ - r₁) := by
      rcases le_or_gt u r₁ with hur₁ | hr₁u
      · linarith [step2F_sub_step3FTilde_lt hq hdom₁ hv₁ hu0 hur₁ hv₂u]
      · obtain ⟨_, hlip_r₁u⟩ := step2F_first_arg_lipschitz_of_le hq hv₂u.fst hr₁ hr₁u.le
        obtain ⟨fr₁, hfr₁⟩ := Part.dom_iff_mem.mp hdom₁
        have hfr₁_le : fr₁ ≤ v₁ := step2F_le_step3FTilde fr₁ hfr₁ v₁ hv₁
        have hmul_le : (2 : ℚ) ^ K * (u - r₁) ≤ (2 : ℚ) ^ K * (r₂ - r₁) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (-((n : ℤ) - (K : ℤ))) := by positivity
        linarith [hlip_r₁u fr₁ hfr₁ v₂ hv₂u]
    have hc := Rat.cast_lt (K := ℝ).mpr hrat; push_cast at hc; exact hc
  · obtain ⟨_, _, u, _, hu0, hur₁, hv₁u⟩ := exists_mem_step2F_of_mem_step3FTilde hv₁
    have hrat : v₁ - v₂ < (2 : ℚ) ^ (-((n : ℤ) - (K : ℤ))) + (2 : ℚ) ^ K * (r₂ - r₁) := by
      linarith [step2F_sub_step3FTilde_lt hq hdom₂ hv₂ hu0 (hur₁.trans hle) hv₁u]
    have hc := Rat.cast_lt (K := ℝ).mpr hrat; push_cast at hc; exact hc
/-- First-argument Lipschitz bound: for $(r_2, n) \in \mathrm{dom}(f)$ and $0 \le r_1 < r_2$,
$\tilde{f}(r_1, n)\downarrow$ and
$|\tilde{f}(r_2, n) - \tilde{f}(r_1, n)| < 2^{-(n - K)} + 2^K |r_2 - r_1|$. -/
theorem step3FTilde_first_arg_lipschitz {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) {K : ℕ} {r₁ r₂ : ℚ} {n : ℕ}
    (hdom₂ : (step2F g q K r₂ n).Dom) (hr₁ : 0 ≤ r₁) (hlt : r₁ < r₂) :
    (step3FTilde g q K r₁ n).Dom ∧
      ∀ v₁ ∈ step3FTilde g q K r₁ n, ∀ v₂ ∈ step3FTilde g q K r₂ n,
        |(v₂ : ℝ) - (v₁ : ℝ)| <
          (2 : ℝ) ^ (-((n : ℤ) - (K : ℤ))) + (2 : ℝ) ^ K * |(r₂ : ℝ) - (r₁ : ℝ)| :=
  step3FTilde_first_arg_lipschitz_of_le hq hdom₂ hr₁ hlt.le
/-- Symmetric strict first-argument Lipschitz bound for any $r_1, r_2$ with
$(r_1, n), (r_2, n) \in \mathrm{dom}(\tilde{f})$. -/
theorem step3FTilde_first_arg_abs_sub_lt {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) {K : ℕ} {r₁ r₂ : ℚ} {n : ℕ} {v₁ v₂ : ℚ}
    (hv₁ : v₁ ∈ step3FTilde g q K r₁ n) (hv₂ : v₂ ∈ step3FTilde g q K r₂ n) :
    |(v₂ : ℝ) - (v₁ : ℝ)| <
      (2 : ℝ) ^ (-((n : ℤ) - (K : ℤ))) + (2 : ℝ) ^ K * |(r₂ : ℝ) - (r₁ : ℝ)| := by
  rcases le_total r₁ r₂ with hle | hle
  · exact (step3FTilde_first_arg_lipschitz_of_le hq
      ((step3FTilde_dom_iff hq K r₂ n).mp hv₂.fst) (nonneg_of_step3FTilde_dom hv₁.fst) hle).2
      v₁ hv₁ v₂ hv₂
  · rw [abs_sub_comm (v₂ : ℝ) (v₁ : ℝ), abs_sub_comm (r₂ : ℝ) (r₁ : ℝ)]
    exact (step3FTilde_first_arg_lipschitz_of_le hq
      ((step3FTilde_dom_iff hq K r₁ n).mp hv₁.fst) (nonneg_of_step3FTilde_dom hv₂.fst) hle).2
      v₂ hv₂ v₁ hv₁
/-- Symmetric non-strict first-argument Lipschitz bound for any $r_1, r_2$ with
$(r_1, n), (r_2, n) \in \mathrm{dom}(\tilde{f})$. -/
theorem step3FTilde_first_arg_abs_sub_le {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) {K : ℕ} {r₁ r₂ : ℚ} {n : ℕ} {v₁ v₂ : ℚ}
    (hv₁ : v₁ ∈ step3FTilde g q K r₁ n) (hv₂ : v₂ ∈ step3FTilde g q K r₂ n) :
    |(v₂ : ℝ) - (v₁ : ℝ)| ≤
      (2 : ℝ) ^ (-((n : ℤ) - (K : ℤ))) + (2 : ℝ) ^ K * |(r₂ : ℝ) - (r₁ : ℝ)| :=
  (step3FTilde_first_arg_abs_sub_lt hq hv₁ hv₂).le
/-- Joint Cauchy-Lipschitz bound for `step3FTilde`: for $m \le n$, $v_1 \in \tilde{f}(r_1, m)$,
and $v_2 \in \tilde{f}(r_2, n)$, $|v_2 - v_1| < 2^{-(m - K - 1)} + 2^K |r_2 - r_1|$. -/
theorem step3FTilde_abs_sub_lt {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) {K : ℕ} {r₁ r₂ : ℚ} {m n : ℕ} (hmn : m ≤ n)
    {v₁ v₂ : ℚ} (hv₁ : v₁ ∈ step3FTilde g q K r₁ m) (hv₂ : v₂ ∈ step3FTilde g q K r₂ n) :
    |(v₂ : ℝ) - (v₁ : ℝ)| <
      (2 : ℝ) ^ (-((m : ℤ) - (K : ℤ) - 1)) + (2 : ℝ) ^ K * |(r₂ : ℝ) - (r₁ : ℝ)| := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · have hlt_pow : (2 : ℝ) ^ (-((m : ℤ) - (K : ℤ))) < (2 : ℝ) ^ (-((m : ℤ) - (K : ℤ) - 1)) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    linarith [step3FTilde_first_arg_abs_sub_lt hq hv₁ hv₂]
  · obtain ⟨hdom_r₂m, hsec⟩ := step3FTilde_second_arg_lipschitz_tight hq
      ((step3FTilde_dom_iff hq K r₂ n).mp hv₂.fst) hlt
    obtain ⟨v_mid, hv_mid⟩ := Part.dom_iff_mem.mp hdom_r₂m
    have htri : |(v₂ : ℝ) - (v₁ : ℝ)| ≤
        |(v₂ : ℝ) - (v_mid : ℝ)| + |(v_mid : ℝ) - (v₁ : ℝ)| := by
      simpa using abs_sub_le (v₂ : ℝ) (v_mid : ℝ) (v₁ : ℝ)
    linarith [hsec v_mid hv_mid v₂ hv₂, step3FTilde_first_arg_abs_sub_lt hq hv₁ hv_mid,
      pow_two_add_self_real K m]
/-- Solovay lower bound $\alpha - \tilde{f}(r, n) < c(\beta - r)$ for $c < 2^K$ and
$r \in \mathrm{LC}(\beta)$. -/
theorem step3FTilde_solovay_bound {g : ℚ →. ℚ} {α β c : ℝ}
    (hg : IsQTranslationFun g β α)
    (hc : ∀ p ∈ leftCut β, ∀ s ∈ g p, α - (s : ℝ) < c * (β - (p : ℝ)))
    {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q) {K : ℕ} (hd : c < (2 : ℝ) ^ K)
    {r : ℚ} (hr : r ∈ leftCut β) (n : ℕ) :
    (step3FTilde g q K r n).Dom ∧
      ∀ vt ∈ step3FTilde g q K r n, α - (vt : ℝ) < c * (β - (r : ℝ)) := by
  obtain ⟨hdom₂, hsol₂⟩ := step2F_solovay_bound hg hc hq hd hr n
  refine ⟨(step3FTilde_dom_iff hq K r n).mpr hdom₂, fun vt hvt ↦ ?_⟩
  obtain ⟨vr, hvr⟩ := Part.dom_iff_mem.mp hdom₂
  have hle : (vr : ℝ) ≤ (vt : ℝ) := Rat.cast_le.mpr (step2F_le_step3FTilde vr hvr vt hvt)
  linarith [hsol₂ vr hvr]
end Claim3

end Papers.arxiv_2410_15563
