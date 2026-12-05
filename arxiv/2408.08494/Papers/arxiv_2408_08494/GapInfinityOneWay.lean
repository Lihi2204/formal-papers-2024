module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08494.GapInfinityCore

import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Way Multi-Instance Gap-Infinity Lower Bound (`arXiv:2408.08494`, §4.2)

Proves the one-way Bob-output multi-instance Gap-infinity communication lower bound
`cor_multi_gap_infinity_oneWay_lb`: any public-coin one-way `b`-bit protocol where Alice sends a
`b`-bit message and Bob locally outputs a `Fin t → Bool` vector solving at least a `γ`-fraction
of `t` independent Gap-infinity instances (with `2 * (1 - δ) * γ > 1`) satisfies
`((2 * (1 - δ) * γ - 1)³ / (32 * log 2)) * (t * n) / s² ≤ b`, with zero `+ t` output overhead.
This sharp one-way bound powers the streaming lower bound in Theorem 4.9 (`LpLowerBound.lean`).

## Main results

- `Papers.arxiv_2408_08494.cor_multi_gap_infinity_oneWay_lb`: one-way `b`-bit Corollary 4.8.
-/

open Cslib Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

public section

namespace Papers.arxiv_2408_08494

/-! ### Hard Distribution for One-Way Multi-Instance Gap-Infinity -/

/-- Conditioning key for one one-way Gap-infinity instance: `(mode, plantedIdx, stepOffsets)`. -/
abbrev OWInstKey (n s : ℕ) : Type := Fin 3 × Fin n × (Fin n → Fin s)

/-- Alice's single-coordinate law at offset `u : Fin s`: uniform on `{u, u + 1}`. -/
noncomputable def owStepA (s : ℕ) (u : Fin s) : PMF (Fin (s + 1)) :=
  (PMF.uniformOfFintype Bool).map fun c ↦ if c then u.succ else u.castSucc

/-- Alice's per-coordinate law given `key = (m, j₀, d)`. -/
noncomputable def owCoordA {n : ℕ} (s : ℕ) (key : OWInstKey n s) (j : Fin n) :
    PMF (Fin (s + 1)) :=
  match key.1 with
  | ⟨0, _⟩ => owStepA s (key.2.2 j)
  | ⟨1, _⟩ => if j = key.2.1 then PMF.pure (Fin.last s) else owStepA s (key.2.2 j)
  | ⟨2, _⟩ => if j = key.2.1 then PMF.pure 0 else owStepA s (key.2.2 j)

/-- Bob's deterministic vector given `key = (m, j₀, d)`. Crucially, modes `1` and `2` yield the
exact same vector `owBobVec s (1, j₀, d) = owBobVec s (2, j₀, d)`. -/
@[expose] def owBobVec {n : ℕ} (s : ℕ) (key : OWInstKey n s) : Fin n → Fin (s + 1) :=
  match key.1 with
  | ⟨0, _⟩ => fun j ↦ (key.2.2 j).succ
  | ⟨1, _⟩ => fun j ↦ if j = key.2.1 then Fin.last s else (key.2.2 j).succ
  | ⟨2, _⟩ => fun j ↦ if j = key.2.1 then Fin.last s else (key.2.2 j).succ

/-- Prior on `OWInstKey n s`. -/
noncomputable def owKeyLaw {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : PMF (OWInstKey n s) :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  (modePMF α hα0 hα1).bind fun m ↦
    (PMF.uniformOfFintype (Fin n)).bind fun j₀ ↦
      (PMF.uniformOfFintype (Fin n → Fin s)).map fun d ↦ (m, j₀, d)

/-- Single-instance joint law of `(key, x)` where Alice holds `x` and Bob holds `owBobVec s key`. -/
noncomputable def owSingleJoint {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : PMF (OWInstKey n s × (Fin n → Fin (s + 1))) :=
  (owKeyLaw hn hs α hα0 hα1).bind fun key ↦ (PMF.pi (owCoordA s key)).map (key, ·)

private lemma owStepA_support_diff_le_one {s : ℕ} {u : Fin s} {a : Fin (s + 1)}
    (ha : a ∈ (owStepA s u).support) : |(a : ℤ) - (u.succ : ℤ)| ≤ 1 := by
  simp only [owStepA, PMF.mem_support_map_iff] at ha
  rcases ha with ⟨c, _, rfl⟩
  cases c <;> (
    simp only [↓reduceIte, Bool.false_eq_true, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one]
    rw [abs_le]; constructor <;> omega)

private lemma owCoordA_support_valid {n s : ℕ} {key : OWInstKey n s}
    {x : Fin n → Fin (s + 1)} (hx : x ∈ (PMF.pi (owCoordA s key)).support) :
    (key.1.val = 0 → GapInfinityZero (boxToInt x) (boxToInt (owBobVec s key))) ∧
    (key.1.val = 1 → GapInfinityZero (boxToInt x) (boxToInt (owBobVec s key))) ∧
    (key.1.val = 2 → GapInfinityOneUnique s (boxToInt x) (boxToInt (owBobVec s key))) := by
  rcases key with ⟨⟨m, hm⟩, j₀, d⟩
  rw [mem_support_pi_iff] at hx
  refine ⟨fun hm0 j ↦ ?_, fun hm1 j ↦ ?_, fun hm2 ↦ ?_⟩
  · subst hm0; exact owStepA_support_diff_le_one (hx j)
  · subst hm1
    have hxj := hx j; dsimp only [owCoordA, owBobVec] at hxj ⊢; rw [boxToInt_apply, boxToInt_apply]
    by_cases hj : j = j₀
    · simp only [hj, ↓reduceIte, PMF.mem_support_pure_iff] at hxj ⊢; simp [hxj]
    · simp only [hj, ↓reduceIte] at hxj ⊢; exact owStepA_support_diff_le_one hxj
  · subst hm2
    refine ⟨j₀, ?_, fun j hj ↦ ?_⟩
    · have hxj := hx j₀; dsimp only [owCoordA, owBobVec] at hxj ⊢
      rw [boxToInt_apply, boxToInt_apply]
      simp only [↓reduceIte, PMF.mem_support_pure_iff] at hxj ⊢; simp [hxj]
    · have hxj := hx j; dsimp only [owCoordA, owBobVec] at hxj ⊢
      rw [boxToInt_apply, boxToInt_apply]
      simp only [hj, ↓reduceIte] at hxj ⊢; exact owStepA_support_diff_le_one hxj

/-- Law of Alice's `b`-bit message `P.msg x` when coordinate `(r, j)` of `x` is clamped to `a`. -/
private noncomputable def owCoordMsgLaw {t n s b : ℕ} {Z : Type*}
    (P : OneWayProtocol b (Fin t → Fin n → Fin (s + 1)) (Fin t → Fin n → Fin (s + 1)) Z)
    (keys : Fin t → OWInstKey n s) (r : Fin t) (j : Fin n)
    (a : Fin (s + 1)) : PMF (BitString b) :=
  (PMF.pi fun r' ↦ PMF.pi fun j' ↦
    if r' = r ∧ j' = j then PMF.pure a else owCoordA s (keys r') j').map P.msg

/-- Deterministic one-way multi-instance Gap-infinity lower bound on boxed inputs. -/
theorem det_multi_gap_infinity_oneWay_lb {t n s b : ℕ}
    (ht : 1 ≤ t) (hn : 1 ≤ n) (hs : 2 ≤ s)
    {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hη_pos : 0 < 2 * (1 - δ) * γ - 1)
    (P : OneWayProtocol b (Fin t → Fin n → Fin (s + 1)) (Fin t → Fin n → Fin (s + 1))
      (Fin t → Bool))
    (hdist :
      let η := 2 * (1 - δ) * γ - 1
      let α := η / 2
      have hα0 : 0 ≤ α := by dsimp only [α, η]; linarith
      have hα1 : α ≤ 1 := by dsimp only [α, η]; nlinarith
      let ν := (PMF.pi fun _ : Fin t ↦ owSingleJoint hn (by omega : 1 ≤ s) α hα0 hα1).map
        fun q ↦ ((fun r ↦ (q r).2), (fun r ↦ owBobVec s (q r).1))
      (ν.toOuterMeasure {xy |
        ¬ MultiGapInfinityUniqueRel t n s γ (multiBoxToInt xy.1) (multiBoxToInt xy.2)
          (P.run xy.1 xy.2)}).toReal ≤ δ) :
    ((2 * (1 - δ) * γ - 1) ^ 3 / (32 * Real.log 2)) *
      (((t * n : ℕ) : ℝ) / (s : ℝ) ^ 2) ≤ (b : ℝ) := by
  classical
  have hs1 : 1 ≤ s := by omega
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin s) := ⟨⟨0, hs1⟩⟩
  let η : ℝ := 2 * (1 - δ) * γ - 1
  let α : ℝ := η / 2
  have hα0 : 0 < α := by dsimp [α, η]; linarith
  have hα_lt1 : α < 1 := by
    have hη_le1 : η ≤ 1 := by dsimp [η]; nlinarith
    dsimp [α]; linarith
  let full := PMF.pi fun _ : Fin t ↦ owSingleJoint hn hs1 α hα0.le hα_lt1.le
  let T : (Fin t → OWInstKey n s × (Fin n → Fin (s + 1))) → BitString b :=
    fun q ↦ P.msg (fun r ↦ (q r).2)
  let keysLaw : PMF (Fin t → OWInstKey n s) :=
    PMF.pi fun _ : Fin t ↦ owKeyLaw hn hs1 α hα0.le hα_lt1.le
  -- Upper bound: `I(X; P.msg X | keys) ≤ log₂ |BitString b| = b`.
  have hI_le_b :
      condMutualInfo (full.map fun q ↦ ((fun r ↦ (q r).1), (fun r ↦ (q r).2), T q)) ≤ (b : ℝ) := by
    refine (condMutualInfo_le_logb_card full _ _ T).trans ?_
    have hcard : (Fintype.card (BitString b) : ℝ) = (2 : ℝ) ^ b := by
      simp [BitString, Fintype.card_bool, Fintype.card_fin]
    rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have houter := sum_condMutualInfo_le_condMutualInfo_pi
    (fun _ : Fin t ↦ owSingleJoint hn hs1 α hα0.le hα_lt1.le) T
  have hfull_fst : full.map (fun q r ↦ (q r).1) = keysLaw := by
    have hpi := (pi_map (fun _ : Fin t ↦ owSingleJoint hn hs1 α hα0.le hα_lt1.le)
      (fun _ ↦ Prod.fst)).symm
    change full.map (fun q r ↦ (q r).1) = PMF.pi fun _ : Fin t ↦
      (owSingleJoint hn hs1 α hα0.le hα_lt1.le).map Prod.fst at hpi
    rw [hpi]
    exact congrArg PMF.pi (funext fun _ ↦ map_fst_bind_pair _ _)
  have hkeys_pos : ∀ ks : Fin t → OWInstKey n s, keysLaw ks ≠ 0 := by
    intro ks; rw [← PMF.mem_support_iff, mem_support_pi_iff]; intro r
    rcases ks r with ⟨m, j₀, d⟩
    simp only [owKeyLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    refine ⟨m, modePMF_ne_zero hα0 hα_lt1 m,
      j₀, by simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply],
      d, by simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply], rfl⟩
  have hfull_cond : ∀ ks : Fin t → OWInstKey n s,
      (conditionalSnd (full.map fun q ↦ ((fun r ↦ (q r).1), q)) ks).map (fun q r ↦ (q r).2) =
        PMF.pi fun r ↦ PMF.pi (owCoordA s (ks r)) := by
    intro ks
    have hsupp : ks ∈ keysLaw.support := hkeys_pos ks
    have h1 := conditionalSnd_pi_joint
      (fun _ : Fin t ↦ owSingleJoint hn hs1 α hα0.le hα_lt1.le) ks
      (by simpa only [owSingleJoint, map_fst_bind_pair] using hsupp)
    have h2 : ∀ r : Fin t,
        conditionalSnd (owSingleJoint hn hs1 α hα0.le hα_lt1.le) (ks r) =
          PMF.pi (owCoordA s (ks r)) := fun r ↦
      conditionalSnd_bind_pair _ _ _ ((mem_support_pi_iff _ _).mp hsupp r)
    simp_rw [h2] at h1; rw [← h1]; ext x
    have hfst1 : (full.map fun q ↦ ((fun r ↦ (q r).1), q)).map Prod.fst =
        full.map fun q r ↦ (q r).1 := by rw [PMF.map_comp]; rfl
    have hfst2 : (full.map fun q ↦ ((fun r ↦ (q r).1), fun r ↦ (q r).2)).map Prod.fst =
        full.map fun q r ↦ (q r).1 := by rw [PMF.map_comp]; rfl
    have hsupp' : ks ∈ (full.map fun q r ↦ (q r).1).support := by rwa [hfull_fst]
    rw [PMF.map_apply, tsum_fintype, conditionalSnd_apply _ _ (by rwa [hfst2])]
    simp_rw [conditionalSnd_apply _ _ (by rwa [hfst1]), ENNReal.div_eq_inv_mul]
    rw [hfst1, hfst2]
    have hpull : ∀ q, (if x = fun r ↦ (q r).2 then
          ((full.map fun q' r ↦ (q' r).1) ks)⁻¹ *
            (full.map fun q' ↦ ((fun r ↦ (q' r).1), q')) (ks, q) else 0) =
        ((full.map fun q' r ↦ (q' r).1) ks)⁻¹ *
          (if x = fun r ↦ (q r).2 then
            (full.map fun q' ↦ ((fun r ↦ (q' r).1), q')) (ks, q) else 0) :=
      fun _ ↦ by split_ifs <;> simp
    simp_rw [hpull, ← Finset.mul_sum]; congr 1
    rw [PMF.map_apply, tsum_fintype]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [PMF.map_apply, tsum_fintype]
    by_cases hx : x = fun r ↦ (q r).2
    · subst hx; simp only [↓reduceIte]
      have hqeq : ∀ q', ((ks, q) = ((fun r ↦ (q' r).1), q') ↔
          q' = q ∧ ks = fun r ↦ (q r).1) := fun q' ↦
        ⟨fun h ↦ by rcases Prod.mk.inj h with ⟨h1, rfl⟩; exact ⟨rfl, h1⟩,
         fun ⟨rfl, h1⟩ ↦ Prod.ext h1 rfl⟩
      simp_rw [hqeq]
      by_cases hk : ks = fun r ↦ (q r).1
      · rw [hk]; simp [full, pi_apply]
      · simp [hk]
    · have hne : (ks, x) ≠ ((fun r ↦ (q r).1), fun r ↦ (q r).2) := fun h ↦ hx (Prod.mk.inj h).2
      simp only [hx, hne, ↓reduceIte]
  -- Per-instance IC bound using `chain_hellingerSq_le` and `sum_condMutualInfo_le_of_cond_pi`.
  let instAvgHsq : Fin t → ℝ := fun r ↦
    ∑ ks : Fin t → OWInstKey n s, (keysLaw ks).toReal *
      if (ks r).1 = 0 then
        ((n : ℝ)⁻¹ * ∑ j : Fin n,
          hellingerSq (owCoordMsgLaw P ks r j 0) (owCoordMsgLaw P ks r j (Fin.last s)))
      else 0
  have hinst_ic : ∀ r : Fin t,
      (n : ℝ) / (2 * (s : ℝ) ^ 2 * Real.log 2) * instAvgHsq r ≤
        condMutualInfo (full.map fun q ↦ ((fun r' ↦ (q r').1), (q r).2, T q)) := by
    intro r
    let Cother : (Fin t → OWInstKey n s × (Fin n → Fin (s + 1))) →
        ({ r' : Fin t // r' ≠ r } → OWInstKey n s) × Fin 3 × Fin n :=
      fun q ↦ (fun r' ↦ (q r'.1).1, (q r).1.1, (q r).1.2.1)
    let embOf : (({ r' : Fin t // r' ≠ r } → OWInstKey n s) × Fin 3 × Fin n) →
        (Fin n → Fin s) → (Fin t → OWInstKey n s) :=
      fun bg d r' ↦ if h : r' = r then (bg.2.1, bg.2.2, d) else bg.1 ⟨r', h⟩
    have hbg_sum : ∀ bg, (full.map Cother) bg = ∑ d : Fin n → Fin s, keysLaw (embOf bg d) := by
      intro bg
      have hcomp : full.map Cother = keysLaw.map (fun ks ↦
          ((fun r' : { r' : Fin t // r' ≠ r } ↦ ks r'.1), (ks r).1, (ks r).2.1)) := by
        rw [← hfull_fst, PMF.map_comp]; rfl
      rw [hcomp, PMF.map_apply, tsum_fintype]
      symm
      refine (Fintype.sum_of_injective (embOf bg) (fun d1 d2 h ↦ by
        have hr := congrFun h r; simp only [embOf, ↓reduceDIte] at hr
        exact (Prod.mk.inj (Prod.mk.inj hr).2).2)
        (fun d ↦ keysLaw (embOf bg d))
        (fun ks ↦ if bg = ((fun r' : { r' : Fin t // r' ≠ r } ↦ ks r'.1), (ks r).1, (ks r).2.1)
          then keysLaw ks else 0) ?_ ?_).trans (Finset.sum_congr rfl fun _ _ ↦ by
            split_ifs <;> rfl)
      · intro ks hks; rw [ite_eq_right_iff]; intro h; exfalso; apply hks
        refine ⟨(ks r).2.2, funext fun r' ↦ ?_⟩; dsimp [embOf]; split_ifs with hr'
        · subst hr'; rcases Prod.mk.inj h with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨hm, hj⟩
          exact Prod.ext hm (Prod.ext hj rfl)
        · exact congrFun (Prod.mk.inj h).1 ⟨r', hr'⟩
      · intro d
        have heq : bg = ((fun r' : { r' : Fin t // r' ≠ r } ↦ embOf bg d r'.1),
            (embOf bg d r).1, (embOf bg d r).2.1) :=
          Prod.ext (funext fun ⟨r', hr'⟩ ↦ by simp [embOf, hr'])
            (Prod.ext (by simp [embOf]) (by simp [embOf]))
        simp only [← heq, ↓reduceIte]
    have hbg_supp : ∀ bg, (full.map Cother) bg ≠ 0 := fun bg ↦ by
      rw [hbg_sum bg]
      let d0 : Fin n → Fin s := fun _ ↦ ⟨0, hs1⟩
      exact ne_of_gt (lt_of_lt_of_le
        (pos_iff_ne_zero.mpr (hkeys_pos (embOf bg d0)))
        (Finset.single_le_sum (f := fun d ↦ keysLaw (embOf bg d))
          (fun _ _ ↦ zero_le) (Finset.mem_univ d0)))
    have hmarg_bg : ∀ bg d,
        (full.map Cother) bg *
          ((conditionalSnd (full.map fun q ↦ (Cother q, q)) bg).map fun q ↦ (q r).1.2.2) d =
          keysLaw (embOf bg d) := by
      intro bg d
      have hmap_d : ((conditionalSnd (full.map fun q ↦ (Cother q, q)) bg).map
          fun q ↦ (q r).1.2.2) d =
          ∑ q, if d = (q r).1.2.2 then conditionalSnd (full.map fun q ↦ (Cother q, q)) bg q
            else 0 := by
        rw [PMF.map_apply, tsum_fintype]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
      rw [hmap_d, Finset.mul_sum]
      have hpt : ∀ q,
          (full.map Cother) bg *
            (if d = (q r).1.2.2 then conditionalSnd (full.map fun q ↦ (Cother q, q)) bg q else 0) =
          if embOf bg d = fun r' ↦ (q r').1 then full q else 0 := fun q ↦ by
        rw [conditionalSnd_map_prodMk_apply full Cother (hbg_supp bg) q]
        by_cases hd : d = (q r).1.2.2
        · subst hd
          simp only [↓reduceIte]
          rw [ENNReal.mul_div_cancel (hbg_supp bg) (PMF.apply_ne_top _ _)]
          have hiff : Cother q = bg ↔ embOf bg (q r).1.2.2 = fun r' ↦ (q r').1 := by
            constructor
            · intro hc; funext r'; dsimp [embOf]; split_ifs with hr'
              · subst hr'; rcases Prod.mk.inj hc with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨hm, hj⟩
                exact Prod.ext hm.symm (Prod.ext hj.symm rfl)
              · exact (congrFun (Prod.mk.inj hc).1 ⟨r', hr'⟩).symm
            · intro he; refine Prod.ext (funext fun ⟨r', hr'⟩ ↦ ?_) (Prod.ext ?_ ?_)
              · have h := congrFun he r'; simp only [embOf, hr', ↓reduceDIte] at h; exact h.symm
              · have h := congrFun he r; simp only [embOf, ↓reduceDIte] at h
                exact (Prod.mk.inj h).1.symm
              · have h := congrFun he r; simp only [embOf, ↓reduceDIte] at h
                exact (Prod.mk.inj (Prod.mk.inj h).2).1.symm
          by_cases hc : Cother q = bg
          · simp only [hc, hiff.mp hc, ↓reduceIte]
          · have hne : embOf bg (q r).1.2.2 ≠ fun r' ↦ (q r').1 := fun he ↦ hc (hiff.mpr he)
            simp only [hc, hne, ↓reduceIte]
        · have hne : embOf bg d ≠ fun r' ↦ (q r').1 := fun he ↦ hd <| by
            have h := congrFun he r; simp only [embOf, ↓reduceDIte] at h
            exact (Prod.mk.inj (Prod.mk.inj h).2).2
          simp only [hd, hne, ↓reduceIte, mul_zero]
      simp_rw [hpt, ← hfull_fst, PMF.map_apply, tsum_fintype]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
    have hcond_bg : ∀ bg d,
        conditionalSnd ((conditionalSnd (full.map fun q ↦ (Cother q, q)) bg).map
            fun q ↦ ((q r).1.2.2, q)) d =
          conditionalSnd (full.map fun q ↦ ((fun r' ↦ (q r').1), q)) (embOf bg d) := by
      intro bg d
      have hd_s : ((conditionalSnd (full.map fun q ↦ (Cother q, q)) bg).map
          fun q ↦ (q r).1.2.2) d ≠ 0 := by
        intro h0; have hm := hmarg_bg bg d; rw [h0, mul_zero] at hm; exact hkeys_pos _ hm.symm
      ext q
      rw [conditionalSnd_map_prodMk_apply _ _ hd_s q,
        conditionalSnd_map_prodMk_apply full (fun q r' ↦ (q r').1)
          (by rw [hfull_fst, ← hmarg_bg bg d]; exact mul_ne_zero (hbg_supp bg) hd_s) q,
        conditionalSnd_map_prodMk_apply full Cother (hbg_supp bg) q, hfull_fst, ← hmarg_bg bg d,
        ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl (hbg_supp bg)) (Or.inl (PMF.apply_ne_top _ _))]
      by_cases h1 : (q r).1.2.2 = d
      · simp only [h1, ↓reduceIte]
        by_cases h2 : Cother q = bg
        · have h3 : (fun r' ↦ (q r').1) = embOf bg d := by
            funext r'; dsimp [embOf]; split_ifs with hr'
            · subst hr'; rcases Prod.mk.inj h2 with ⟨_, h2'⟩; rcases Prod.mk.inj h2' with ⟨hm, hj⟩
              exact Prod.ext hm (Prod.ext hj h1)
            · exact congrFun (Prod.mk.inj h2).1 ⟨r', hr'⟩
          simp only [h2, h3, ↓reduceIte]; ring
        · have h3 : (fun r' ↦ (q r').1) ≠ embOf bg d := fun he ↦ h2 <| by
            refine Prod.ext (funext fun ⟨r', hr'⟩ ↦ ?_) (Prod.ext ?_ ?_)
            · have h := congrFun he r'; simp only [embOf, hr', ↓reduceDIte] at h; exact h
            · have h := congrFun he r; simp only [embOf, ↓reduceDIte] at h; exact (Prod.mk.inj h).1
            · have h := congrFun he r; simp only [embOf, ↓reduceDIte] at h
              exact (Prod.mk.inj (Prod.mk.inj h).2).1
          simp only [h2, h3, ↓reduceIte, mul_zero]
      · have h3 : (fun r' ↦ (q r').1) ≠ embOf bg d := fun he ↦ h1 <| by
          have h := congrFun he r; simp only [embOf, ↓reduceDIte] at h
          exact (Prod.mk.inj (Prod.mk.inj h).2).2
        simp only [h1, h3, ↓reduceIte, mul_zero]
    let eKey : (Fin t → OWInstKey n s) ≃
        (({ r' : Fin t // r' ≠ r } → OWInstKey n s) × Fin 3 × Fin n) × (Fin n → Fin s) :=
      { toFun := fun ks ↦ (((fun r' ↦ ks r'.1), (ks r).1, (ks r).2.1), (ks r).2.2)
        invFun := fun p r' ↦ if h : r' = r then (p.1.2.1, p.1.2.2, p.2) else p.1.1 ⟨r', h⟩
        left_inv := fun ks ↦ funext fun r' ↦ by by_cases h : r' = r <;> simp [h]
        right_inv := fun ⟨⟨f, m, j₀⟩, d⟩ ↦
          Prod.ext (Prod.ext (funext fun ⟨r', hr'⟩ ↦ by simp [hr']) (by simp)) (by simp) }
    have hsplit : condMutualInfo (full.map fun q ↦ ((fun r' ↦ (q r').1), (q r).2, T q)) =
        ∑ bg, ((full.map Cother) bg).toReal *
          condMutualInfo ((conditionalSnd (full.map fun q ↦ (Cother q, q)) bg).map
            fun q ↦ ((q r).1.2.2, (q r).2, T q)) := by
      rw [condMutualInfo_map_eq_sum full (fun q r' ↦ (q r').1) (fun q ↦ (q r).2) T, hfull_fst,
        Fintype.sum_equiv eKey
          (fun ks ↦ (keysLaw ks).toReal *
            mutualInfo ((conditionalSnd (full.map fun q ↦ ((fun r' ↦ (q r').1), q)) ks).map
              fun q ↦ ((q r).2, T q)))
          (fun p ↦ (keysLaw (embOf p.1 p.2)).toReal *
            mutualInfo ((conditionalSnd (full.map fun q ↦ ((fun r' ↦ (q r').1), q))
              (embOf p.1 p.2)).map fun q ↦ ((q r).2, T q)))
          (fun ks ↦ by
            have hback : embOf (eKey ks).1 (eKey ks).2 = ks := eKey.left_inv ks
            rw [hback]),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun bg _ ↦ ?_
      rw [condMutualInfo_map_eq_sum _ (fun q ↦ (q r).1.2.2) (fun q ↦ (q r).2) T, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← mul_assoc, ← ENNReal.toReal_mul, hmarg_bg bg d, hcond_bg bg d]
    rw [hsplit]
    have hbg_ge : ∀ bg,
        (n : ℝ) / (2 * (s : ℝ) ^ 2 * Real.log 2) *
          (∑ d : Fin n → Fin s, (keysLaw (embOf bg d)).toReal *
            if bg.2.1 = 0 then
              ((n : ℝ)⁻¹ * ∑ j : Fin n,
                hellingerSq (owCoordMsgLaw P (embOf bg d) r j 0)
                  (owCoordMsgLaw P (embOf bg d) r j (Fin.last s)))
            else 0) ≤
        ((full.map Cother) bg).toReal *
          condMutualInfo ((conditionalSnd (full.map fun q ↦ (Cother q, q)) bg).map
            fun q ↦ ((q r).1.2.2, (q r).2, T q)) := by
      intro bg
      by_cases hm0 : bg.2.1 = 0
      · simp only [hm0, ↓reduceIte]
        let νbg := conditionalSnd (full.map fun q ↦ (Cother q, q)) bg
        let Q_coord : (Fin n → Fin s) → Fin n → Fin (s + 1) → PMF (BitString b) :=
          fun d j a ↦ owCoordMsgLaw P (embOf bg d) r j a
        have hQ_indep : ∀ d j u a, Q_coord (Function.update d j u) j a = Q_coord d j a := by
          intro d j u a; dsimp [Q_coord, owCoordMsgLaw]
          congr 1; refine congrArg PMF.pi (funext fun r' ↦ congrArg PMF.pi (funext fun j' ↦ ?_))
          by_cases h1 : r' = r ∧ j' = j
          · simp [h1]
          · simp only [h1, ↓reduceIte]; by_cases hr' : r' = r
            · subst hr'; have hj' : j' ≠ j := fun hj ↦ h1 ⟨rfl, hj⟩
              simp [embOf, owCoordA, hm0, hj']
            · simp [embOf, hr']
        have hkeys_unif : ∀ d : Fin n → Fin s,
            (keysLaw (embOf bg d)).toReal =
              ((full.map Cother) bg).toReal * ((Fintype.card (Fin n → Fin s) : ℝ))⁻¹ := by
          intro d
          have hconst : ∀ d1 d2, keysLaw (embOf bg d1) = keysLaw (embOf bg d2) := by
            intro d1 d2; dsimp [keysLaw]
            refine Finset.prod_congr rfl fun r' _ ↦ ?_
            by_cases hr' : r' = r
            · subst hr'; simp only [embOf, ↓reduceDIte, owKeyLaw]
              rw [PMF.bind_apply, PMF.bind_apply]; refine tsum_congr fun m ↦ ?_; congr 1
              rw [PMF.bind_apply, PMF.bind_apply]; refine tsum_congr fun j₀ ↦ ?_; congr 1
              rw [PMF.map_apply, PMF.map_apply]
              simp only [PMF.uniformOfFintype_apply, Prod.mk.injEq]
              by_cases hmj : bg.2.1 = m ∧ bg.2.2 = j₀
              · simp only [hmj, true_and, eq_comm (a := d1), eq_comm (a := d2), tsum_ite_eq]
              · simp only [← and_assoc, hmj, false_and, ↓reduceIte, tsum_zero]
            · simp [embOf, hr']
          have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → Fin s) := by
            exact_mod_cast Fintype.card_pos (α := Fin n → Fin s)
          have htot : ((full.map Cother) bg).toReal =
              (Fintype.card (Fin n → Fin s) : ℝ) * (keysLaw (embOf bg d)).toReal := by
            rw [hbg_sum bg, ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
            simp_rw [hconst _ d, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [htot]; field_simp [hcard_pos.ne']
        simp_rw [hkeys_unif]
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((n : ℝ) / _), mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hinner_ds :
            ∑ j : Fin n, condMutualInfo (νbg.map fun q ↦ ((q r).1.2.2, (q r).2 j, T q)) ≤
              condMutualInfo (νbg.map fun q ↦ ((q r).1.2.2, (q r).2, T q)) := by
          refine sum_condMutualInfo_le_of_cond_pi νbg (fun q ↦ (q r).1.2.2)
            (fun q j ↦ (q r).2 j) T (fun d j ↦ owStepA s (d j)) fun d _ ↦ ?_
          rw [hcond_bg bg d]
          have h1 : ((conditionalSnd (full.map fun q ↦ ((fun r' ↦ (q r').1), q))
                (embOf bg d)).map fun q j ↦ (q r).2 j) =
              ((conditionalSnd (full.map fun q ↦ ((fun r' ↦ (q r').1), q))
                (embOf bg d)).map fun q r' ↦ (q r').2).map fun xs ↦ xs r := by
            rw [PMF.map_comp]; rfl
          rw [h1, hfull_cond (embOf bg d), pi_map_eval]
          simp only [embOf, ↓reduceDIte, hm0]; rfl
        have hcoord_ge : ∀ j : Fin n,
            ((Fintype.card (Fin n → Fin s) : ℝ))⁻¹ *
              ∑ d : Fin n → Fin s,
                hellingerSq (Q_coord d j 0) (Q_coord d j (Fin.last s)) /
                  (2 * (s : ℝ) ^ 2 * Real.log 2) ≤
            condMutualInfo (νbg.map fun q ↦ ((q r).1.2.2, (q r).2 j, T q)) := by
          intro j
          rw [condMutualInfo_map_eq_sum]
          have hd_weight : ∀ d : Fin n → Fin s,
              ((νbg.map fun q ↦ (q r).1.2.2) d).toReal =
                ((Fintype.card (Fin n → Fin s) : ℝ))⁻¹ := fun d ↦ by
            have htr := congrArg ENNReal.toReal (hmarg_bg bg d)
            rw [ENNReal.toReal_mul, hkeys_unif d] at htr
            exact mul_left_cancel₀ (ENNReal.toReal_pos (hbg_supp bg) (PMF.apply_ne_top _ _)).ne' htr
          have hd_js : ∀ d : Fin n → Fin s,
              hellingerSq (Q_coord d j (d j).castSucc) (Q_coord d j (d j).succ) /
                (2 * Real.log 2) ≤
              mutualInfo ((conditionalSnd (νbg.map fun q ↦ ((q r).1.2.2, q)) d).map
                fun q ↦ ((q r).2 j, T q)) := by
            intro d
            rw [hcond_bg bg d]
            have hrew : ((conditionalSnd (full.map fun q ↦ ((fun r' ↦ (q r').1), q))
                  (embOf bg d)).map fun q ↦ ((q r).2 j, T q)) =
                ((conditionalSnd (full.map fun q ↦ ((fun r' ↦ (q r').1), q))
                  (embOf bg d)).map fun q r' ↦ (q r').2).map fun xs ↦ (xs r j, P.msg xs) := by
              rw [PMF.map_comp]; rfl
            rw [hrew, hfull_cond (embOf bg d)]
            have hlaw_pair :
                ((PMF.pi fun r' ↦ PMF.pi (owCoordA s (embOf bg d r'))).map
                  fun xs ↦ (xs r j, P.msg xs)) =
                (owStepA s (d j)).bind fun a ↦ (Q_coord d j a).map (a, ·) := by
              ext ⟨a, m⟩
              rw [PMF.map_apply, tsum_fintype, bind_map_prodMk_apply]
              dsimp [Q_coord, owCoordMsgLaw]
              rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
              refine Finset.sum_congr rfl fun xs _ ↦ ?_
              by_cases hm : m = P.msg xs
              · by_cases ha : a = xs r j
                · subst ha; subst hm; simp only [↓reduceIte, pi_apply]
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
                    ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
                  have hr1 : ∏ r' ∈ Finset.univ.erase r, ∏ j',
                      (if r' = r ∧ j' = j then PMF.pure (xs r j)
                        else owCoordA s (embOf bg d r') j') (xs r' j') =
                      ∏ r' ∈ Finset.univ.erase r, ∏ j', owCoordA s (embOf bg d r') j' (xs r' j') :=
                    Finset.prod_congr rfl fun r' hr' ↦ Finset.prod_congr rfl fun j' _ ↦ by
                      simp [(Finset.mem_erase.mp hr').1]
                  rw [hr1, ← mul_assoc]; congr 1
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
                    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
                  have hr2 : ∏ j' ∈ Finset.univ.erase j,
                      (if r = r ∧ j' = j then PMF.pure (xs r j)
                        else owCoordA s (embOf bg d r) j') (xs r j') =
                      ∏ j' ∈ Finset.univ.erase j, owCoordA s (embOf bg d r) j' (xs r j') :=
                    Finset.prod_congr rfl fun j' hj' ↦ by simp [(Finset.mem_erase.mp hj').1]
                  rw [hr2]; simp [embOf, owCoordA, hm0]
                · simp only [hm, Prod.mk.injEq, ha, false_and, ↓reduceIte]
                  have hz : (PMF.pi fun r' ↦ PMF.pi fun j' ↦
                      if r' = r ∧ j' = j then PMF.pure a else owCoordA s (embOf bg d r') j') xs =
                      0 := by
                    rw [pi_apply]; refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
                    rw [pi_apply]
                    exact Finset.prod_eq_zero (Finset.mem_univ j)
                      (by simp [PMF.pure_apply, Ne.symm ha])
                  simp [hz]
              · simp [hm]
            rw [hlaw_pair]
            let u := d j
            have hne : u.castSucc ≠ u.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
            let e : Bool → Fin (s + 1) := fun c ↦ if c then u.succ else u.castSucc
            have he : Function.Injective e := fun c1 c2 h ↦ by
              cases c1 <;> cases c2 <;> simp [e, hne, hne.symm] at h ⊢
            have hmix : ((owStepA s u).bind fun a ↦ (Q_coord d j a).map (a, ·)) =
                (unifBitMixture (Q_coord d j u.succ) (Q_coord d j u.castSucc)).map
                  (Prod.map e id) := by
              dsimp only [owStepA]; rw [unifBitMixture_eq_bind]
              simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp]
              congr 1; funext c; cases c <;> simp [e, Function.comp_def]
            rw [hmix, mutualInfo_map_prodMap_fst _ he, hellingerSq_comm]
            have hjs := hellingerSq_le_two_mul_log_two_mul_mutualInfo
              (Q_coord d j u.succ) (Q_coord d j u.castSucc)
            rw [div_le_iff₀ (mul_pos (by norm_num) (Real.log_pos (by norm_num)))]; linarith
          simp_rw [hd_weight]; rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          let eD : (Fin n → Fin s) ≃ ({ j' : Fin n // j' ≠ j } → Fin s) × Fin s :=
            { toFun := fun d ↦ (fun j' ↦ d j'.1, d j)
              invFun := fun q j' ↦ if h : j' = j then q.2 else q.1 ⟨j', h⟩
              left_inv := fun d ↦ funext fun j' ↦ by by_cases h : j' = j <;> simp [h]
              right_inv := fun ⟨f, u⟩ ↦ Prod.ext (funext fun ⟨j', hj'⟩ ↦ by simp [hj']) (by simp) }
          refine le_trans ?_ (Finset.sum_le_sum fun d _ ↦ hd_js d)
          rw [Fintype.sum_equiv eD
                (fun d ↦ hellingerSq (Q_coord d j 0) (Q_coord d j (Fin.last s)) /
                  (2 * (s : ℝ) ^ 2 * Real.log 2))
                (fun q ↦ hellingerSq (Q_coord (eD.symm q) j 0)
                  (Q_coord (eD.symm q) j (Fin.last s)) / (2 * (s : ℝ) ^ 2 * Real.log 2))
                (fun d ↦ by simp),
              Fintype.sum_prod_type,
              Fintype.sum_equiv eD
                (fun d ↦ hellingerSq (Q_coord d j (d j).castSucc) (Q_coord d j (d j).succ) /
                  (2 * Real.log 2))
                (fun q ↦ hellingerSq (Q_coord (eD.symm q) j (eD.symm q j).castSucc)
                  (Q_coord (eD.symm q) j (eD.symm q j).succ) / (2 * Real.log 2))
                (fun d ↦ by simp),
              Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun drest _ ↦ ?_
          let d0 : Fin n → Fin s := eD.symm (drest, ⟨0, hs1⟩)
          have hinv_eq : ∀ u : Fin s, Q_coord (eD.symm (drest, u)) j = Q_coord d0 j := fun u ↦ by
            have hupd : eD.symm (drest, u) = Function.update d0 j u := funext fun j' ↦ by
              dsimp [eD, d0, Function.update]; by_cases h : j' = j <;> simp [h]
            rw [hupd]; funext a; exact hQ_indep d0 j u a
          have hLHS : ∑ u : Fin s,
              hellingerSq (Q_coord (eD.symm (drest, u)) j 0)
                (Q_coord (eD.symm (drest, u)) j (Fin.last s)) / (2 * (s : ℝ) ^ 2 * Real.log 2) =
              hellingerSq (Q_coord d0 j 0) (Q_coord d0 j (Fin.last s)) /
                (2 * (s : ℝ) * Real.log 2) := by
            simp_rw [hinv_eq]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
            have hlog_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
            field_simp [hs_pos.ne', hlog_pos.ne']
          have hRHS : ∑ u : Fin s,
              hellingerSq (Q_coord (eD.symm (drest, u)) j (eD.symm (drest, u) j).castSucc)
                (Q_coord (eD.symm (drest, u)) j (eD.symm (drest, u) j).succ) / (2 * Real.log 2) =
              (∑ u : Fin s, hellingerSq (Q_coord d0 j u.castSucc) (Q_coord d0 j u.succ)) /
                (2 * Real.log 2) := by
            simp_rw [hinv_eq, ← Finset.sum_div]; congr 1
            refine Finset.sum_congr rfl fun u _ ↦ by simp [eD]
          rw [hLHS, hRHS]
          have hch := chain_hellingerSq_le (Q_coord d0 j)
          have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
          have hlog_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have hsum_j := (Finset.sum_le_sum fun j _ ↦ hcoord_ge j).trans hinner_ds
        refine le_trans ?_ hsum_j
        rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_)
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hlog_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
        dsimp [Q_coord]; field_simp [hn_pos.ne', hlog_pos.ne', hs_pos.ne']
      · simp only [hm0, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (condMutualInfo_nonneg _)
    have hsum_bg := Finset.sum_le_sum (s := Finset.univ) fun bg _ ↦ hbg_ge bg
    rw [← Finset.mul_sum] at hsum_bg
    refine le_trans ?_ hsum_bg
    apply le_of_eq; congr 1; dsimp [instAvgHsq]
    exact (Fintype.sum_equiv eKey
      (fun ks ↦ (keysLaw ks).toReal * if (ks r).1 = 0 then
        (n : ℝ)⁻¹ * ∑ j : Fin n, hellingerSq (owCoordMsgLaw P ks r j 0)
          (owCoordMsgLaw P ks r j (Fin.last s)) else 0)
      (fun p ↦ (keysLaw (embOf p.1 p.2)).toReal * if p.1.2.1 = 0 then
        (n : ℝ)⁻¹ * ∑ j : Fin n, hellingerSq (owCoordMsgLaw P (embOf p.1 p.2) r j 0)
          (owCoordMsgLaw P (embOf p.1 p.2) r j (Fin.last s)) else 0)
      fun ks ↦ by
        have hback : embOf (eKey ks).1 (eKey ks).2 = ks := eKey.left_inv ks
        rw [hback]; rfl).trans (Fintype.sum_prod_type _)
  -- Apply shared `mode_reweight_sum_hsq_ge`!
  let errAt : Fin t → (Fin t → OWInstKey n s) → ℝ := fun r ks ↦
    ((PMF.pi fun r' ↦ PMF.pi (owCoordA s (ks r'))).toOuterMeasure
      {xs | P.run xs (fun r' ↦ owBobVec s (ks r')) r ≠ decide ((ks r).1 = 2)}).toReal
  have hdist_step : ∀ (r : Fin t) (ks : Fin t → OWInstKey n s) (j : Fin n), (ks r).1 = 0 →
      1 - errAt r (Function.update ks r (1, j, (ks r).2.2)) -
          errAt r (Function.update ks r (2, j, (ks r).2.2)) ≤
        Real.sqrt 2 * hellingerDist (owCoordMsgLaw P ks r j 0)
          (owCoordMsgLaw P ks r j (Fin.last s)) := by
    intro r ks j hkr0
    let y12 : Fin t → Fin n → Fin (s + 1) :=
      fun r' ↦ owBobVec s (Function.update ks r (1, j, (ks r).2.2) r')
    have hy_eq : (fun r' ↦ owBobVec s (Function.update ks r (2, j, (ks r).2.2) r')) = y12 := by
      funext r'; dsimp [y12]
      by_cases hr' : r' = r
      · subst hr'; simp [owBobVec]
      · simp [hr']
    have hlaw_upd : ∀ (m : Fin 3) (a : Fin (s + 1)),
        (m = 1 → a = Fin.last s) → (m = 2 → a = 0) → m ≠ 0 →
        (PMF.pi fun r' ↦ PMF.pi (owCoordA s (Function.update ks r (m, j, (ks r).2.2) r'))) =
          (PMF.pi fun r' ↦ PMF.pi fun j' ↦
            if r' = r ∧ j' = j then PMF.pure a else owCoordA s (ks r') j') := by
      intro m a hm1 hm2 hm0
      refine congrArg PMF.pi (funext fun r' ↦ congrArg PMF.pi (funext fun j' ↦ ?_))
      by_cases hr' : r' = r
      · subst hr'
        rcases (by omega : m.val = 0 ∨ m.val = 1 ∨ m.val = 2) with h0 | h1 | h2
        · exact (hm0 (Fin.ext h0)).elim
        · have hm' : m = 1 := Fin.ext h1; subst hm'; rw [hm1 rfl]
          by_cases hj' : j' = j <;> simp [hj', owCoordA, hkr0]
        · have hm' : m = 2 := Fin.ext h2; subst hm'; rw [hm2 rfl]
          by_cases hj' : j' = j <;> simp [hj', owCoordA, hkr0]
      · simp [hr']
    let p1 := owCoordMsgLaw P ks r j (Fin.last s)
    let p2 := owCoordMsgLaw P ks r j 0
    let S : Set (BitString b) := {msg | P.dec msg y12 r = true}
    have hp1_err : errAt r (Function.update ks r (1, j, (ks r).2.2)) =
        (p1.toOuterMeasure S).toReal := by
      dsimp [errAt, p1, owCoordMsgLaw, S, y12]
      rw [PMF.toOuterMeasure_map_apply,
        ← hlaw_upd 1 (Fin.last s) (fun _ ↦ rfl) (fun h ↦ by cases h) (by decide)]
      congr 2; ext xs; simp [OneWayProtocol.run_eq]
    have hp2_err : errAt r (Function.update ks r (2, j, (ks r).2.2)) =
        (p2.toOuterMeasure Sᶜ).toReal := by
      dsimp [errAt, p2, owCoordMsgLaw, S]
      rw [PMF.toOuterMeasure_map_apply,
        ← hlaw_upd 2 0 (fun h ↦ by cases h) (fun _ ↦ rfl) (by decide), hy_eq]
      congr 2; ext xs; simp [OneWayProtocol.run_eq]
    rw [hp1_err, hp2_err]
    exact (one_sub_err_le_dist p1 p2 S).trans (dist_le_sqrt_two_mul_hellingerDist p2 p1)
  have havg_err :
      ((t : ℝ)⁻¹ * ∑ r : Fin t, ∑ ks : Fin t → OWInstKey n s, (keysLaw ks).toReal * errAt r ks) ≤
        1 - (1 - δ) * γ := by
    let Good := {q : Fin t → OWInstKey n s × (Fin n → Fin (s + 1)) |
      MultiGapInfinityUniqueRel t n s γ
        (multiBoxToInt fun r ↦ (q r).2) (multiBoxToInt fun r ↦ owBobVec s (q r).1)
        (P.run (fun r ↦ (q r).2) (fun r ↦ owBobVec s (q r).1))}
    have hgood_ge : 1 - δ ≤ (full.toOuterMeasure Good).toReal := by
      have hcompl := toOuterMeasure_toReal_add_compl full Good
      have herr_eq : (full.toOuterMeasure Goodᶜ).toReal ≤ δ := by
        have hrew : full.toOuterMeasure Goodᶜ =
            (full.map fun q ↦ ((fun r ↦ (q r).2), (fun r ↦ owBobVec s (q r).1))).toOuterMeasure
              {xy | ¬ MultiGapInfinityUniqueRel t n s γ (multiBoxToInt xy.1) (multiBoxToInt xy.2)
                (P.run xy.1 xy.2)} := by
          rw [PMF.toOuterMeasure_map_apply]; rfl
        rw [hrew]; exact hdist
      linarith
    have hcorr_eq :
        ∑ q : Fin t → OWInstKey n s × (Fin n → Fin (s + 1)), (full q).toReal *
          (((Finset.univ.filter fun r : Fin t ↦
            P.run (fun r' ↦ (q r').2) (fun r' ↦ owBobVec s (q r').1) r =
              decide ((q r).1.1 = 2)).card : ℝ) / (t : ℝ)) =
        1 - (t : ℝ)⁻¹ * ∑ r : Fin t, ∑ ks : Fin t → OWInstKey n s,
          (keysLaw ks).toReal * errAt r ks := by
      have hpt : ∀ q : Fin t → OWInstKey n s × (Fin n → Fin (s + 1)),
          (((Finset.univ.filter fun r : Fin t ↦
            P.run (fun r' ↦ (q r').2) (fun r' ↦ owBobVec s (q r').1) r =
              decide ((q r).1.1 = 2)).card : ℝ) / (t : ℝ)) =
          1 - (t : ℝ)⁻¹ * ∑ r : Fin t,
            (if P.run (fun r' ↦ (q r').2) (fun r' ↦ owBobVec s (q r').1) r ≠
                decide ((q r).1.1 = 2) then (1 : ℝ) else 0) := fun q ↦ by
        have hsum1 : ((Finset.univ.filter fun r : Fin t ↦
              P.run (fun r' ↦ (q r').2) (fun r' ↦ owBobVec s (q r').1) r =
                decide ((q r).1.1 = 2)).card : ℝ) +
            ∑ r : Fin t, (if P.run (fun r' ↦ (q r').2) (fun r' ↦ owBobVec s (q r').1) r ≠
                decide ((q r).1.1 = 2) then (1 : ℝ) else 0) = (t : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hc : (Finset.univ.filter fun r : Fin t ↦
              P.run (fun r' ↦ (q r').2) (fun r' ↦ owBobVec s (q r').1) r ≠
                decide ((q r).1.1 = 2)) =
            (Finset.univ.filter fun r : Fin t ↦
              P.run (fun r' ↦ (q r').2) (fun r' ↦ owBobVec s (q r').1) r =
                decide ((q r).1.1 = 2))ᶜ := by ext r; simp
          rw [hc, ← Nat.cast_add, Finset.card_add_card_compl, Fintype.card_fin]
        have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
        field_simp [ht_pos.ne']; linarith
      simp_rw [hpt, mul_sub, Finset.sum_sub_distrib, mul_one, sum_toReal]
      congr 1
      have hswap : ∑ q : Fin t → OWInstKey n s × (Fin n → Fin (s + 1)),
          (full q).toReal * ((t : ℝ)⁻¹ * ∑ r : Fin t,
            (if P.run (fun r' ↦ (q r').2) (fun r' ↦ owBobVec s (q r').1) r ≠
                decide ((q r).1.1 = 2) then (1 : ℝ) else 0)) =
          (t : ℝ)⁻¹ * ∑ r : Fin t, ∑ q : Fin t → OWInstKey n s × (Fin n → Fin (s + 1)),
            (full q).toReal *
              (if P.run (fun r' ↦ (q r').2) (fun r' ↦ owBobVec s (q r').1) r ≠
                decide ((q r).1.1 = 2) then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hswap]; congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hfull_eq : full = keysLaw.bind fun ks ↦
          (PMF.pi fun r' ↦ PMF.pi (owCoordA s (ks r'))).map fun xs r' ↦ (ks r', xs r') := by
        dsimp [full, keysLaw, owSingleJoint]; rw [pi_bind]
        refine congrArg (PMF.bind _) (funext fun ks ↦ ?_)
        exact pi_map (fun r' ↦ PMF.pi (owCoordA s (ks r'))) (fun r' x ↦ (ks r', x))
      have hlhs : ∑ q : Fin t → OWInstKey n s × (Fin n → Fin (s + 1)), (full q).toReal *
            (if P.run (fun r' ↦ (q r').2) (fun r' ↦ owBobVec s (q r').1) r ≠ decide ((q r).1.1 = 2)
              then (1 : ℝ) else 0) =
          (full.toOuterMeasure {q | P.run (fun r' ↦ (q r').2)
            (fun r' ↦ owBobVec s (q r').1) r ≠ decide ((q r).1.1 = 2)}).toReal := by
        rw [toOuterMeasure_toReal_eq_sum_ite]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd h1 h2
        · exact absurd h3 h1
        · rfl
      rw [hlhs, hfull_eq, toOuterMeasure_bind_toReal]
      refine Finset.sum_congr rfl fun ks _ ↦ by
        congr 1; dsimp [errAt]; rw [PMF.toOuterMeasure_map_apply]; rfl
    have hlhs_ge : (1 - δ) * γ ≤
        ∑ q : Fin t → OWInstKey n s × (Fin n → Fin (s + 1)), (full q).toReal *
          (((Finset.univ.filter fun r : Fin t ↦
            P.run (fun r' ↦ (q r').2) (fun r' ↦ owBobVec s (q r').1) r =
              decide ((q r).1.1 = 2)).card : ℝ) / (t : ℝ)) := by
      calc (1 - δ) * γ
          ≤ (full.toOuterMeasure Good).toReal * γ := mul_le_mul_of_nonneg_right hgood_ge hγ0.le
        _ = ∑ q, (full q).toReal * (if q ∈ Good then γ else 0) := by
            rw [toOuterMeasure_toReal_eq_sum_ite, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> ring
        _ ≤ _ := by
            refine Finset.sum_le_sum fun q _ ↦ ?_
            by_cases hq : q ∈ full.support
            · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              by_cases hG : q ∈ Good
              · simp only [hG, ↓reduceIte]
                have hv_r : ∀ r : Fin t,
                    ((q r).1.1.val = 0 →
                      GapInfinityZero (boxToInt (q r).2) (boxToInt (owBobVec s (q r).1))) ∧
                    ((q r).1.1.val = 1 →
                      GapInfinityZero (boxToInt (q r).2) (boxToInt (owBobVec s (q r).1))) ∧
                    ((q r).1.1.val = 2 →
                      GapInfinityOneUnique s (boxToInt (q r).2)
                        (boxToInt (owBobVec s (q r).1))) := by
                  intro r
                  have hqr := (mem_support_pi_iff _ _).mp hq r
                  simp only [owSingleJoint, PMF.mem_support_bind_iff,
                    PMF.mem_support_map_iff] at hqr
                  rcases hqr with ⟨key, _, x, hx, heq⟩
                  rcases Prod.mk.inj heq with ⟨hk, hx'⟩
                  rw [hk, hx'] at hx; exact owCoordA_support_valid hx
                have hrel := hG fun r ↦ by
                  rcases (by omega : (q r).1.1.val = 0 ∨ (q r).1.1.val = 1 ∨ (q r).1.1.val = 2) with
                    h0 | h1 | h2
                  · exact Or.inl ((hv_r r).1 h0)
                  · exact Or.inl ((hv_r r).2.1 h1)
                  · exact Or.inr ((hv_r r).2.2 h2)
                have hsub : (Finset.univ.filter fun r : Fin t ↦
                    GapInfinityUniqueRel s (boxToInt (q r).2) (boxToInt (owBobVec s (q r).1))
                      (P.run (fun r' ↦ (q r').2) (fun r' ↦ owBobVec s (q r').1) r)) ⊆
                    (Finset.univ.filter fun r : Fin t ↦
                      P.run (fun r' ↦ (q r').2) (fun r' ↦ owBobVec s (q r').1) r =
                        decide ((q r).1.1 = 2)) := by
                  intro r hr; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  have hrelr := (Finset.mem_filter.mp hr).2
                  rcases (by omega : (q r).1.1.val = 0 ∨ (q r).1.1.val = 1 ∨ (q r).1.1.val = 2) with
                    h0 | h1 | h2
                  · have hne : (q r).1.1 ≠ 2 := fun h ↦ by have := congrArg Fin.val h; omega
                    simp [hne, hrelr.1 ((hv_r r).1 h0)]
                  · have hne : (q r).1.1 ≠ 2 := fun h ↦ by have := congrArg Fin.val h; omega
                    simp [hne, hrelr.1 ((hv_r r).2.1 h1)]
                  · rw [show (q r).1.1 = 2 from Fin.ext h2]; simp [hrelr.2 ((hv_r r).2.2 h2)]
                rw [le_div_iff₀ (Nat.cast_pos.mpr ht)]
                exact hrel.trans (by exact_mod_cast Finset.card_le_card hsub)
              · simp only [hG, ↓reduceIte]; positivity
            · simp [(PMF.apply_eq_zero_iff full q).mpr hq]
    linarith
  have hsum_hsq_ge := mode_reweight_sum_hsq_ge (K := Fin n → Fin s) ht hn hγ0 hγ1 hδ0 hη_pos
    errAt (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun r ks j ↦ hellingerDist (owCoordMsgLaw P ks r j 0) (owCoordMsgLaw P ks r j (Fin.last s)))
    hdist_step havg_err
  simp only [hellingerDist_sq] at hsum_hsq_ge
  have hchain : (n : ℝ) / (2 * (s : ℝ) ^ 2 * Real.log 2) * ((α * η ^ 2 / 8) * (t : ℝ)) ≤
      (b : ℝ) := by
    calc (n : ℝ) / (2 * (s : ℝ) ^ 2 * Real.log 2) * ((α * η ^ 2 / 8) * (t : ℝ))
        ≤ (n : ℝ) / (2 * (s : ℝ) ^ 2 * Real.log 2) * ∑ r : Fin t, instAvgHsq r :=
          mul_le_mul_of_nonneg_left hsum_hsq_ge (by
            have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity)
      _ = ∑ r : Fin t, (n : ℝ) / (2 * (s : ℝ) ^ 2 * Real.log 2) * instAvgHsq r := Finset.mul_sum ..
      _ ≤ ∑ r : Fin t, condMutualInfo (full.map fun q ↦ ((fun r' ↦ (q r').1), (q r).2, T q)) :=
          Finset.sum_le_sum fun r _ ↦ hinst_ic r
      _ ≤ condMutualInfo (full.map fun q ↦ ((fun r' ↦ (q r').1), (fun r' ↦ (q r').2), T q)) :=
          houter
      _ ≤ (b : ℝ) := hI_le_b
  refine le_trans ?_ hchain
  apply le_of_eq; dsimp [α, η]; rw [Nat.cast_mul]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hlog_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  field_simp [hs_pos.ne', hlog_pos.ne']; ring

/-- **One-way multi-instance Gap-infinity lower bound (sharp one-way Corollary 4.8)**:
Any public-coin one-way `b`-bit protocol where Alice sends `b` bits and Bob locally outputs
`Fin t → Bool` solving at least a `γ`-fraction of `t` independent Gap-infinity instances (of length
`n` and gap `s ≥ 2`, even under the unique-hard-coordinate promise) with error `δ` satisfying
`2 * (1 - δ) * γ > 1` satisfies
`((2 * (1 - δ) * γ - 1)³ / (32 * log 2)) * (t * n) / s² ≤ b`. -/
theorem cor_multi_gap_infinity_oneWay_lb {t n s b : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) (hs : 2 ≤ s)
    {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hη_pos : 0 < 2 * (1 - δ) * γ - 1)
    (π : PublicCoinOneWay b (Fin t → Fin n → ℤ) (Fin t → Fin n → ℤ) (Fin t → Bool))
    (hsol : π.Solves δ (MultiGapInfinityUniqueRel t n s γ)
      (multiBoxDomain t n s) (multiBoxDomain t n s)) :
    ((2 * (1 - δ) * γ - 1) ^ 3 / (32 * Real.log 2)) *
      (((t * n : ℕ) : ℝ) / (s : ℝ) ^ 2) ≤ (b : ℝ) := by
  have hs1 : 1 ≤ s := by omega
  let η : ℝ := 2 * (1 - δ) * γ - 1
  let α : ℝ := η / 2
  have hα0 : 0 ≤ α := by dsimp [α, η]; linarith
  have hα1 : α ≤ 1 := by dsimp [α, η]; nlinarith
  let restrictP : OneWayProtocol b (Fin t → Fin n → ℤ) (Fin t → Fin n → ℤ) (Fin t → Bool) →
      OneWayProtocol b (Fin t → Fin n → Fin (s + 1)) (Fin t → Fin n → Fin (s + 1)) (Fin t → Bool) :=
    fun P ↦ ⟨fun x ↦ P.msg (multiBoxToInt x), fun msg y ↦ P.dec msg (multiBoxToInt y)⟩
  let πBox : PublicCoinOneWay b (Fin t → Fin n → Fin (s + 1))
      (Fin t → Fin n → Fin (s + 1)) (Fin t → Bool) := π.map restrictP
  have hsolBox : πBox.Solves δ
      (fun x y z ↦ MultiGapInfinityUniqueRel t n s γ (multiBoxToInt x) (multiBoxToInt y) z)
      Set.univ Set.univ := by
    intro x _ y _
    refine le_trans ?_ (hsol (multiBoxToInt x) (multiBoxToInt_mem_multiBoxDomain x)
      (multiBoxToInt y) (multiBoxToInt_mem_multiBoxDomain y))
    rw [PublicCoinOneWay.errorProb_eq, PublicCoinOneWay.errorProb_eq]
    rw [PMF.toOuterMeasure_map_apply]
    exact le_of_eq (congrArg ENNReal.toReal (congrArg π.toOuterMeasure (Set.ext fun P ↦ by
      simp [restrictP, OneWayProtocol.run_eq])))
  let ν := (PMF.pi fun _ : Fin t ↦ owSingleJoint hn hs1 α hα0 hα1).map
    fun q ↦ ((fun r ↦ (q r).2), (fun r ↦ owBobVec s (q r).1))
  obtain ⟨PBox, _, hPBox_err⟩ := hsolBox.exists_distributionalError_le ν
    (fun _ _ ↦ ⟨trivial, trivial⟩)
  exact det_multi_gap_infinity_oneWay_lb ht hn hs hγ0 hγ1 hδ0 hη_pos PBox hPBox_err

end Papers.arxiv_2408_08494
end
