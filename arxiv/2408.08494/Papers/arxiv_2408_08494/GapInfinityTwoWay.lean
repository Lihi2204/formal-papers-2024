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
# Two-Way Gap-Infinity Lower Bounds (`arXiv:2408.08494`, Theorem 4.7 & Corollary 4.8)

Proves Corollary 4.8 (`cor_multi_gap_infinity_lb`) and Theorem 4.7 (`thm_gap_infinity_lb`,
`thm_gap_infinity_lb_nine_tenths`) of Li–Lin–Woodruff (`arXiv:2408.08494`) for general two-way
interactive `Cslib.Communication.PublicCoin` protocols via the `[BJKS04]` information-complexity
method and cut-and-paste staircase Hellinger bound from `GapInfinityCore.lean`.

## Main results

- `Papers.arxiv_2408_08494.cor_multi_gap_infinity_lb`: Corollary 4.8 (`lem:gap`,
  `main.tex:758–761`) for two-way `PublicCoin` protocols whenever `2 * (1 - δ) * γ > 1`.
- `Papers.arxiv_2408_08494.thm_gap_infinity_lb`,
  `Papers.arxiv_2408_08494.thm_gap_infinity_lb_nine_tenths`: Theorem 4.7 (`[BJKS04]`,
  `main.tex:752–754`).
-/

open Cslib Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

public section

namespace Papers.arxiv_2408_08494

/-! ### Hard Distribution on `t` Independent Two-Way Gap-Infinity Instances -/

/-- Single-coordinate conditioning key `(u, dir) : Fin s × Bool`. -/
abbrev StepKey (s : ℕ) : Type := Fin s × Bool

/-- Alice's single-coordinate law given `k = (u, dir)`. -/
noncomputable def stepLawA (s : ℕ) (k : StepKey s) : PMF (Fin (s + 1)) :=
  if k.2 then PMF.pure k.1.castSucc
  else (PMF.uniformOfFintype Bool).map fun c ↦ if c then k.1.succ else k.1.castSucc

/-- Bob's single-coordinate law given `k = (u, dir)`. -/
noncomputable def stepLawB (s : ℕ) (k : StepKey s) : PMF (Fin (s + 1)) :=
  if k.2 then (PMF.uniformOfFintype Bool).map fun c ↦ if c then k.1.succ else k.1.castSucc
  else PMF.pure k.1.succ

/-- Single-coordinate joint law `(a, b) ~ stepLawA × stepLawB`. -/
noncomputable def stepLaw (s : ℕ) (k : StepKey s) : PMF (Fin (s + 1) × Fin (s + 1)) :=
  (stepLawA s k).bind fun a ↦ (stepLawB s k).map (a, ·)

private lemma stepLaw_support_diff_le_one {s : ℕ} {k : StepKey s}
    {ab : Fin (s + 1) × Fin (s + 1)} (hab : ab ∈ (stepLaw s k).support) :
    |(ab.1 : ℤ) - (ab.2 : ℤ)| ≤ 1 := by
  rcases k with ⟨u, dir⟩
  dsimp [stepLaw, stepLawA, stepLawB] at hab
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
      PMF.mem_support_pure_iff] at hab
    rcases hab with ⟨a, ⟨c, _, rfl⟩, b, rfl, hpair⟩
    rcases Prod.mk.inj hpair with ⟨h1, h2⟩
    rw [← h1, ← h2]
    cases c <;> (
      simp only [↓reduceIte, Bool.false_eq_true, Fin.val_castSucc, Fin.val_succ,
        Nat.cast_add, Nat.cast_one]
      rw [abs_le]; constructor <;> omega)
  · simp only [↓reduceIte, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
      PMF.mem_support_map_iff] at hab
    rcases hab with ⟨a, rfl, b, ⟨c, _, rfl⟩, hpair⟩
    rcases Prod.mk.inj hpair with ⟨h1, h2⟩
    rw [← h1, ← h2]
    cases c <;> (
      simp only [↓reduceIte, Bool.false_eq_true, Fin.val_castSucc, Fin.val_succ,
        Nat.cast_add, Nat.cast_one]
      rw [abs_le]; constructor <;> omega)

/-- Conditioning key for one two-way Gap-infinity instance of length `n` and gap `s`. -/
abbrev InstKey (n s : ℕ) : Type := Fin 3 × Fin n × (Fin n → StepKey s)

/-- Per-coordinate Alice law for a single instance given `key = (m, j₀, d)`. -/
noncomputable def coordLawA {n : ℕ} (s : ℕ) (key : InstKey n s) (j : Fin n) : PMF (Fin (s + 1)) :=
  match key.1 with
  | ⟨0, _⟩ => stepLawA s (key.2.2 j)
  | ⟨1, _⟩ => if j = key.2.1 then PMF.pure (Fin.last s) else stepLawA s (key.2.2 j)
  | ⟨2, _⟩ => if j = key.2.1 then PMF.pure 0 else stepLawA s (key.2.2 j)

/-- Per-coordinate Bob law for a single instance given `key = (m, j₀, d)`. -/
noncomputable def coordLawB {n : ℕ} (s : ℕ) (key : InstKey n s) (j : Fin n) : PMF (Fin (s + 1)) :=
  match key.1 with
  | ⟨0, _⟩ => stepLawB s (key.2.2 j)
  | ⟨1, _⟩ => if j = key.2.1 then PMF.pure (Fin.last s) else stepLawB s (key.2.2 j)
  | ⟨2, _⟩ => if j = key.2.1 then PMF.pure (Fin.last s) else stepLawB s (key.2.2 j)

/-- Joint law of `(x, y)` for one instance given `key`. -/
noncomputable def instPairLaw {n : ℕ} (s : ℕ) (key : InstKey n s) :
    PMF ((Fin n → Fin (s + 1)) × (Fin n → Fin (s + 1))) :=
  (PMF.pi (coordLawA s key)).bind fun x ↦ (PMF.pi (coordLawB s key)).map (x, ·)

/-- Prior on `InstKey n s`. -/
noncomputable def instKeyLaw {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : PMF (InstKey n s) :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  (modePMF α hα0 hα1).bind fun m ↦
    (PMF.uniformOfFintype (Fin n)).bind fun j₀ ↦
      (PMF.uniformOfFintype (Fin n → StepKey s)).map fun d ↦ (m, j₀, d)

/-- Single-instance joint distribution of `(key, (x, y))`. -/
noncomputable def singleInstJoint {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    PMF (InstKey n s × ((Fin n → Fin (s + 1)) × (Fin n → Fin (s + 1)))) :=
  (instKeyLaw hn hs α hα0 hα1).bind fun key ↦ (instPairLaw s key).map (key, ·)

private lemma instPairLaw_support_valid {n s : ℕ} {key : InstKey n s}
    {xy : (Fin n → Fin (s + 1)) × (Fin n → Fin (s + 1))}
    (hxy : xy ∈ (instPairLaw s key).support) :
    (key.1.val = 0 → GapInfinityZero (boxToInt xy.1) (boxToInt xy.2)) ∧
    (key.1.val = 1 → GapInfinityZero (boxToInt xy.1) (boxToInt xy.2)) ∧
    (key.1.val = 2 → GapInfinityOneUnique s (boxToInt xy.1) (boxToInt xy.2)) := by
  rcases key with ⟨⟨m, hm⟩, j₀, d⟩
  rcases xy with ⟨x, y⟩
  simp only [instPairLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hxy
  rcases hxy with ⟨x', hx', y', hy', hpair⟩
  rcases Prod.mk.inj hpair with ⟨hx_eq, hy_eq⟩
  rw [hx_eq] at hx'; rw [hy_eq] at hy'
  rw [mem_support_pi_iff] at hx' hy'
  have hstep : ∀ j, x j ∈ (stepLawA s (d j)).support → y j ∈ (stepLawB s (d j)).support →
      |(x j : ℤ) - (y j : ℤ)| ≤ 1 := fun j hxj hyj ↦
    stepLaw_support_diff_le_one (k := d j) (ab := (x j, y j)) (by
      simp only [stepLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
      exact ⟨x j, hxj, y j, hyj, rfl⟩)
  refine ⟨fun hm0 j ↦ ?_, fun hm1 j ↦ ?_, fun hm2 ↦ ?_⟩
  · subst hm0; exact hstep j (hx' j) (hy' j)
  · subst hm1
    have hxj := hx' j; have hyj := hy' j; dsimp [coordLawA, coordLawB] at hxj hyj
    by_cases hj : j = j₀
    · simp only [hj, ↓reduceIte, PMF.mem_support_pure_iff] at hxj hyj
      dsimp only; rw [boxToInt_apply, boxToInt_apply, hj, hxj, hyj]; simp
    · simp only [hj, ↓reduceIte] at hxj hyj; exact hstep j hxj hyj
  · subst hm2
    refine ⟨j₀, ?_, fun j hj ↦ ?_⟩
    · have hxj := hx' j₀; have hyj := hy' j₀; dsimp [coordLawA, coordLawB] at hxj hyj
      simp only [↓reduceIte, PMF.mem_support_pure_iff] at hxj hyj
      dsimp only; rw [boxToInt_apply, boxToInt_apply, hxj, hyj]; simp
    · have hxj := hx' j; have hyj := hy' j; dsimp [coordLawA, coordLawB] at hxj hyj
      simp only [hj, ↓reduceIte] at hxj hyj; exact hstep j hxj hyj

private lemma instPairLaw_zero_eq_pi {n s : ℕ} (j₀ : Fin n) (d : Fin n → StepKey s) :
    (instPairLaw s (0, j₀, d)).map (fun xy j ↦ (xy.1 j, xy.2 j)) =
      PMF.pi (fun j : Fin n ↦ stepLaw s (d j)) := by
  ext w
  rw [PMF.map_apply, tsum_fintype, pi_apply]
  have huniq : ∀ xy : (Fin n → Fin (s + 1)) × (Fin n → Fin (s + 1)),
      ((w = fun j ↦ (xy.1 j, xy.2 j)) ↔ xy = (fun j ↦ (w j).1, fun j ↦ (w j).2)) :=
    fun ⟨x, y⟩ ↦
      ⟨fun h ↦ Prod.ext (funext fun j ↦ (congrArg Prod.fst (congrFun h j)).symm)
        (funext fun j ↦ (congrArg Prod.snd (congrFun h j)).symm),
       fun h ↦ by rw [h]⟩
  simp_rw [huniq]
  rw [Finset.sum_ite_eq' Finset.univ (fun j ↦ (w j).1, fun j ↦ (w j).2)]
  simp only [Finset.mem_univ, ↓reduceIte, instPairLaw, bind_map_prodMk_apply, pi_apply,
    coordLawA, coordLawB, stepLaw]
  rw [← Finset.prod_mul_distrib]

/-- Transcript distribution obtained by clamping coordinate `(r, j)` to `(a, b)`. -/
private noncomputable def coordTranscriptLaw {t n s : ℕ} {Z : Type*}
    (p : Protocol (Fin t → Fin n → Fin (s + 1)) (Fin t → Fin n → Fin (s + 1)) Z)
    (keys : Fin t → InstKey n s) (r : Fin t) (j : Fin n)
    (a b : Fin (s + 1)) : PMF (Fin p.leafCount) :=
  let μA : PMF (Fin t → Fin n → Fin (s + 1)) :=
    PMF.pi fun r' ↦ PMF.pi fun j' ↦
      if r' = r ∧ j' = j then PMF.pure a else coordLawA s (keys r') j'
  let μB : PMF (Fin t → Fin n → Fin (s + 1)) :=
    PMF.pi fun r' ↦ PMF.pi fun j' ↦
      if r' = r ∧ j' = j then PMF.pure b else coordLawB s (keys r') j'
  (μA.bind fun x ↦ μB.map (x, ·)).map fun xy ↦ p.leaf xy.1 xy.2

private lemma coordTranscriptLaw_cut_and_paste {t n s : ℕ} {Z : Type*}
    (p : Protocol (Fin t → Fin n → Fin (s + 1)) (Fin t → Fin n → Fin (s + 1)) Z)
    (keys : Fin t → InstKey n s) (r : Fin t) (j : Fin n)
    (a a' b b' : Fin (s + 1)) :
    hellingerDist (coordTranscriptLaw p keys r j a b) (coordTranscriptLaw p keys r j a' b') =
      hellingerDist (coordTranscriptLaw p keys r j a b') (coordTranscriptLaw p keys r j a' b) := by
  classical
  refine hellingerDist_cut_and_paste (coordTranscriptLaw p keys r j) ?_ a a' b b'
  let μA : Fin (s + 1) → PMF (Fin t → Fin n → Fin (s + 1)) := fun a ↦
    PMF.pi fun r' ↦ PMF.pi fun j' ↦
      if r' = r ∧ j' = j then PMF.pure a else coordLawA s (keys r') j'
  let μB : Fin (s + 1) → PMF (Fin t → Fin n → Fin (s + 1)) := fun b ↦
    PMF.pi fun r' ↦ PMF.pi fun j' ↦
      if r' = r ∧ j' = j then PMF.pure b else coordLawB s (keys r') j'
  refine ⟨fun ℓ a ↦ (μA a).toOuterMeasure (p.leafAlice ℓ),
    fun ℓ b ↦ (μB b).toOuterMeasure (p.leafBob ℓ), fun a b ℓ ↦ ?_⟩
  change (((μA a).bind fun x ↦ (μB b).map (x, ·)).map fun xy ↦ p.leaf xy.1 xy.2) ℓ = _
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  dsimp only
  have hpt : ∀ x y,
      (if ℓ = p.leaf x y then ((μA a).bind fun x' ↦ (μB b).map (x', ·)) (x, y) else 0) =
      (if x ∈ p.leafAlice ℓ then μA a x else 0) *
        (if y ∈ p.leafBob ℓ then μB b y else 0) := fun x y ↦ by
    have hiff : (ℓ = p.leaf x y) ↔ (x ∈ p.leafAlice ℓ ∧ y ∈ p.leafBob ℓ) := by
      rw [eq_comm, p.leaf_eq_iff]
    rw [bind_map_prodMk_apply]
    simp only [hiff]
    by_cases hx : x ∈ p.leafAlice ℓ <;> by_cases hy : y ∈ p.leafBob ℓ <;> simp [hx, hy]
  have hsum_pt : (∑ x, ∑ y,
      if ℓ = p.leaf x y then ((μA a).bind fun x ↦ (μB b).map (x, ·)) (x, y) else 0) =
      ∑ x, ∑ y, (if x ∈ p.leafAlice ℓ then μA a x else 0) *
        (if y ∈ p.leafBob ℓ then μB b y else 0) :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hpt x y
  refine (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    split_ifs <;> rfl).trans (hsum_pt.trans ?_)
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype]
  simp only [Set.indicator]

/-- Deterministic two-way multi-instance Gap-infinity lower bound on the boxed input space. -/
private theorem det_multi_gap_infinity_lb {t n s : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) (hs : 2 ≤ s)
    {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hη_pos : 0 < 2 * (1 - δ) * γ - 1)
    (p : Protocol (Fin t → Fin n → Fin (s + 1)) (Fin t → Fin n → Fin (s + 1)) (Fin t → Bool))
    (hdist :
      let η := 2 * (1 - δ) * γ - 1
      let α := η / 2
      have hα0 : 0 ≤ α := by dsimp only [α, η]; linarith
      have hα1 : α ≤ 1 := by dsimp only [α, η]; nlinarith
      let ν := (PMF.pi fun _ : Fin t ↦ singleInstJoint hn (by omega : 1 ≤ s) α hα0 hα1).map
        fun q ↦ ((fun r ↦ (q r).2.1), (fun r ↦ (q r).2.2))
      p.distributionalError ν
        (fun x y z ↦ MultiGapInfinityUniqueRel t n s γ (multiBoxToInt x) (multiBoxToInt y) z) ≤
        δ) :
    ((2 * (1 - δ) * γ - 1) ^ 3 / (320 * Real.log 2)) *
      (((t * n : ℕ) : ℝ) / (s : ℝ) ^ 2) ≤ (p.depth : ℝ) := by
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
  let full := PMF.pi fun _ : Fin t ↦ singleInstJoint hn hs1 α hα0.le hα_lt1.le
  let T : (Fin t → InstKey n s × ((Fin n → Fin (s + 1)) × (Fin n → Fin (s + 1)))) →
      Fin p.leafCount :=
    fun q ↦ p.leaf (fun r ↦ (q r).2.1) (fun r ↦ (q r).2.2)
  let keysLaw : PMF (Fin t → InstKey n s) :=
    PMF.pi fun _ : Fin t ↦ instKeyLaw hn hs1 α hα0.le hα_lt1.le
  have hI_le_depth :
      condMutualInfo (full.map fun q ↦ ((fun r ↦ (q r).1), (fun r ↦ (q r).2), T q)) ≤
        (p.depth : ℝ) :=
    (condMutualInfo_le_logb_card full _ _ T).trans (by
      simpa [Fintype.card_fin] using p.logb_leafCount_le_depth)
  have houter := sum_condMutualInfo_le_condMutualInfo_pi
    (fun _ : Fin t ↦ singleInstJoint hn hs1 α hα0.le hα_lt1.le) T
  have hfull_fst : full.map (fun q r ↦ (q r).1) = keysLaw := by
    dsimp [full, keysLaw, singleInstJoint]; rw [← pi_map]
    exact congrArg PMF.pi (funext fun _ ↦ map_fst_bind_pair _ _)
  have hkeys_pos : ∀ ks : Fin t → InstKey n s, keysLaw ks ≠ 0 := by
    intro ks; rw [← PMF.mem_support_iff, mem_support_pi_iff]; intro r
    rcases ks r with ⟨⟨m, hm⟩, j₀, d⟩
    simp only [instKeyLaw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    refine ⟨⟨m, hm⟩, (by rw [PMF.mem_support_iff]; exact modePMF_ne_zero hα0 hα_lt1 _),
      j₀, (by rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
              exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)),
      d, (by rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
             exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)), rfl⟩
  have hfull_cond : ∀ ks : Fin t → InstKey n s,
      (conditionalSnd (full.map fun q ↦ ((fun r ↦ (q r).1), q)) ks).map (fun q r ↦ (q r).2) =
        PMF.pi fun r ↦ instPairLaw s (ks r) := by
    intro ks
    have hsupp : ks ∈ keysLaw.support := hkeys_pos ks
    have h1 := conditionalSnd_pi_joint
      (fun _ : Fin t ↦ singleInstJoint hn hs1 α hα0.le hα_lt1.le) ks
      (by simpa only [singleInstJoint, map_fst_bind_pair] using hsupp)
    have h2 : ∀ r : Fin t,
        conditionalSnd (singleInstJoint hn hs1 α hα0.le hα_lt1.le) (ks r) =
          instPairLaw s (ks r) := fun r ↦
      conditionalSnd_bind_pair _ _ _ ((mem_support_pi_iff _ _).mp hsupp r)
    simp_rw [h2] at h1; rw [← h1]; ext xy
    have hfst1 : (full.map fun q ↦ ((fun r ↦ (q r).1), q)).map Prod.fst =
        full.map fun q r ↦ (q r).1 := by rw [PMF.map_comp]; rfl
    have hfst2 : (full.map fun q ↦ ((fun r ↦ (q r).1), fun r ↦ (q r).2)).map Prod.fst =
        full.map fun q r ↦ (q r).1 := by rw [PMF.map_comp]; rfl
    have hsupp' : ks ∈ (full.map fun q r ↦ (q r).1).support := by rwa [hfull_fst]
    rw [PMF.map_apply, tsum_fintype, conditionalSnd_apply _ _ (by rwa [hfst2])]
    simp_rw [conditionalSnd_apply _ _ (by rwa [hfst1]), ENNReal.div_eq_inv_mul]
    rw [hfst1, hfst2]
    have hpull : ∀ q, (if xy = fun r ↦ (q r).2 then
          ((full.map fun q' r ↦ (q' r).1) ks)⁻¹ *
            (full.map fun q' ↦ ((fun r ↦ (q' r).1), q')) (ks, q) else 0) =
        ((full.map fun q' r ↦ (q' r).1) ks)⁻¹ *
          (if xy = fun r ↦ (q r).2 then
            (full.map fun q' ↦ ((fun r ↦ (q' r).1), q')) (ks, q) else 0) :=
      fun _ ↦ by split_ifs <;> simp
    simp_rw [hpull, ← Finset.mul_sum]; congr 1
    rw [PMF.map_apply, tsum_fintype]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [PMF.map_apply, tsum_fintype]
    by_cases hxy : xy = fun r ↦ (q r).2
    · subst hxy; simp only [↓reduceIte]
      have hqeq : ∀ q', ((ks, q) = ((fun r ↦ (q' r).1), q') ↔
          q' = q ∧ ks = fun r ↦ (q r).1) := fun q' ↦
        ⟨fun h ↦ by rcases Prod.mk.inj h with ⟨h1, rfl⟩; exact ⟨rfl, h1⟩,
         fun ⟨rfl, h1⟩ ↦ Prod.ext h1 rfl⟩
      simp_rw [hqeq]
      by_cases hk : ks = fun r ↦ (q r).1
      · rw [hk]; simp [full, pi_apply]
      · simp [hk]
    · have hne : (ks, xy) ≠ ((fun r ↦ (q r).1), fun r ↦ (q r).2) := fun h ↦ hxy (Prod.mk.inj h).2
      simp only [hxy, hne, ↓reduceIte]
  -- Per-instance IC bound via conditioning on `bg = (ks_{-r}, m_r, j₀_r)` and
  -- `sum_condMutualInfo_le_of_cond_pi`.
  let instAvgHsq : Fin t → ℝ := fun r ↦
    ∑ ks : Fin t → InstKey n s, (keysLaw ks).toReal *
      if (ks r).1 = 0 then
        ((n : ℝ)⁻¹ * ∑ j : Fin n,
          hellingerSq (coordTranscriptLaw p ks r j 0 (Fin.last s))
            (coordTranscriptLaw p ks r j (Fin.last s) (Fin.last s)))
      else 0
  have hinst_ic : ∀ r : Fin t,
      (n : ℝ) / (20 * (s : ℝ) ^ 2 * Real.log 2) * instAvgHsq r ≤
        condMutualInfo (full.map fun q ↦ ((fun r' ↦ (q r').1), (q r).2, T q)) := by
    intro r
    let Cother : (Fin t → InstKey n s × ((Fin n → Fin (s + 1)) × (Fin n → Fin (s + 1)))) →
        ({ r' : Fin t // r' ≠ r } → InstKey n s) × Fin 3 × Fin n :=
      fun q ↦ (fun r' ↦ (q r'.1).1, (q r).1.1, (q r).1.2.1)
    let embOf : (({ r' : Fin t // r' ≠ r } → InstKey n s) × Fin 3 × Fin n) →
        (Fin n → StepKey s) → (Fin t → InstKey n s) :=
      fun bg d r' ↦ if h : r' = r then (bg.2.1, bg.2.2, d) else bg.1 ⟨r', h⟩
    have hbg_sum : ∀ bg, (full.map Cother) bg = ∑ d : Fin n → StepKey s, keysLaw (embOf bg d) := by
      intro bg
      have hcomp : full.map Cother = keysLaw.map fun ks ↦
          ((fun r' : { r' : Fin t // r' ≠ r } ↦ ks r'.1), (ks r).1, (ks r).2.1) := by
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
      let d0 : Fin n → StepKey s := fun _ ↦ (⟨0, hs1⟩, false)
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
    let eKey : (Fin t → InstKey n s) ≃
        (({ r' : Fin t // r' ≠ r } → InstKey n s) × Fin 3 × Fin n) × (Fin n → StepKey s) :=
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
        (n : ℝ) / (20 * (s : ℝ) ^ 2 * Real.log 2) *
          (∑ d : Fin n → StepKey s, (keysLaw (embOf bg d)).toReal *
            if bg.2.1 = 0 then
              ((n : ℝ)⁻¹ * ∑ j : Fin n,
                hellingerSq (coordTranscriptLaw p (embOf bg d) r j 0 (Fin.last s))
                  (coordTranscriptLaw p (embOf bg d) r j (Fin.last s) (Fin.last s)))
            else 0) ≤
        ((full.map Cother) bg).toReal *
          condMutualInfo ((conditionalSnd (full.map fun q ↦ (Cother q, q)) bg).map
            fun q ↦ ((q r).1.2.2, (q r).2, T q)) := by
      intro bg
      by_cases hm0 : bg.2.1 = 0
      · simp only [hm0, ↓reduceIte]
        let νbg := conditionalSnd (full.map fun q ↦ (Cother q, q)) bg
        let P_coord : (Fin n → StepKey s) → Fin n → Fin (s + 1) → Fin (s + 1) →
            PMF (Fin p.leafCount) := fun d j a b ↦ coordTranscriptLaw p (embOf bg d) r j a b
        have hP_indep : ∀ d j k a b, P_coord (Function.update d j k) j a b = P_coord d j a b := by
          intro d j k a b; dsimp [P_coord, coordTranscriptLaw]
          congr 2
          · refine congrArg PMF.pi (funext fun r' ↦ congrArg PMF.pi (funext fun j' ↦ ?_))
            by_cases h1 : r' = r ∧ j' = j
            · simp [h1]
            · simp only [h1, ↓reduceIte]; by_cases hr' : r' = r
              · subst hr'; have hj' : j' ≠ j := fun hj ↦ h1 ⟨rfl, hj⟩
                simp [embOf, coordLawA, hm0, hj']
              · simp [embOf, hr']
          · funext x; congr 1
            refine congrArg PMF.pi (funext fun r' ↦ congrArg PMF.pi (funext fun j' ↦ ?_))
            by_cases h1 : r' = r ∧ j' = j
            · simp [h1]
            · simp only [h1, ↓reduceIte]; by_cases hr' : r' = r
              · subst hr'; have hj' : j' ≠ j := fun hj ↦ h1 ⟨rfl, hj⟩
                simp [embOf, coordLawB, hm0, hj']
              · simp [embOf, hr']
        have hkeys_unif : ∀ d : Fin n → StepKey s,
            (keysLaw (embOf bg d)).toReal =
              ((full.map Cother) bg).toReal * ((Fintype.card (Fin n → StepKey s) : ℝ))⁻¹ := by
          intro d
          have hconst : ∀ d1 d2, keysLaw (embOf bg d1) = keysLaw (embOf bg d2) := by
            intro d1 d2; dsimp [keysLaw]
            refine Finset.prod_congr rfl fun r' _ ↦ ?_
            by_cases hr' : r' = r
            · subst hr'; simp only [embOf, ↓reduceDIte, instKeyLaw]
              rw [PMF.bind_apply, PMF.bind_apply]; refine tsum_congr fun m ↦ ?_; congr 1
              rw [PMF.bind_apply, PMF.bind_apply]; refine tsum_congr fun j₀ ↦ ?_; congr 1
              rw [PMF.map_apply, PMF.map_apply]
              simp only [PMF.uniformOfFintype_apply, Prod.mk.injEq]
              by_cases hmj : bg.2.1 = m ∧ bg.2.2 = j₀
              · simp only [hmj, true_and, eq_comm (a := d1), eq_comm (a := d2), tsum_ite_eq]
              · simp only [← and_assoc, hmj, false_and, ↓reduceIte, tsum_zero]
            · simp [embOf, hr']
          have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → StepKey s) := by
            exact_mod_cast Fintype.card_pos (α := Fin n → StepKey s)
          have htot : ((full.map Cother) bg).toReal =
              (Fintype.card (Fin n → StepKey s) : ℝ) * (keysLaw (embOf bg d)).toReal := by
            rw [hbg_sum bg, ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
            simp_rw [hconst _ d, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [htot]; field_simp [hcard_pos.ne']
        simp_rw [hkeys_unif]
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((n : ℝ) / _), mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hinner_ds :
            ∑ j : Fin n, condMutualInfo (νbg.map fun q ↦
                ((q r).1.2.2, ((q r).2.1 j, (q r).2.2 j), T q)) ≤
              condMutualInfo (νbg.map fun q ↦ ((q r).1.2.2, (q r).2, T q)) := by
          have hcongr_full : condMutualInfo (νbg.map fun q ↦
                ((q r).1.2.2, (fun j : Fin n ↦ ((q r).2.1 j, (q r).2.2 j)), T q)) =
              condMutualInfo (νbg.map fun q ↦ ((q r).1.2.2, (q r).2, T q)) := by
            let e : ((Fin n → Fin (s + 1)) × (Fin n → Fin (s + 1))) →
                (Fin n → Fin (s + 1) × Fin (s + 1)) := fun xy j ↦ (xy.1 j, xy.2 j)
            have he : Function.Injective e := fun ⟨x1, y1⟩ ⟨x2, y2⟩ h ↦
              Prod.ext (funext fun j ↦ congrArg Prod.fst (congrFun h j))
                (funext fun j ↦ congrArg Prod.snd (congrFun h j))
            exact condMutualInfo_map_congr_mid _ _ _ he fun _ _ ↦ rfl
          rw [← hcongr_full]
          refine sum_condMutualInfo_le_of_cond_pi νbg (fun q ↦ (q r).1.2.2)
            (fun q j ↦ ((q r).2.1 j, (q r).2.2 j)) T (fun d j ↦ stepLaw s (d j)) fun d _ ↦ ?_
          rw [hcond_bg bg d]
          have h1 : ((conditionalSnd (full.map fun q ↦ ((fun r' ↦ (q r').1), q))
                (embOf bg d)).map fun q j ↦ ((q r).2.1 j, (q r).2.2 j)) =
              ((conditionalSnd (full.map fun q ↦ ((fun r' ↦ (q r').1), q))
                (embOf bg d)).map fun q r' ↦ (q r').2).map fun xys j ↦
                  ((xys r).1 j, (xys r).2 j) := by
            rw [PMF.map_comp]; rfl
          rw [h1, hfull_cond (embOf bg d)]
          have h2 : ((PMF.pi fun r' ↦ instPairLaw s (embOf bg d r')).map
                fun xys j ↦ ((xys r).1 j, (xys r).2 j)) =
              ((PMF.pi fun r' ↦ instPairLaw s (embOf bg d r')).map fun xys ↦ xys r).map
                fun xy j ↦ (xy.1 j, xy.2 j) := by rw [PMF.map_comp]; rfl
          rw [h2, pi_map_eval]; simp only [embOf, ↓reduceDIte, hm0]
          exact instPairLaw_zero_eq_pi bg.2.2 d
        have hcoord_ge : ∀ j : Fin n,
            ((Fintype.card (Fin n → StepKey s) : ℝ))⁻¹ *
              ∑ d : Fin n → StepKey s,
                hellingerSq (P_coord d j 0 (Fin.last s)) (P_coord d j (Fin.last s) (Fin.last s)) /
                  (20 * (s : ℝ) ^ 2 * Real.log 2) ≤
            condMutualInfo (νbg.map fun q ↦ ((q r).1.2.2, ((q r).2.1 j, (q r).2.2 j), T q)) := by
          intro j
          rw [condMutualInfo_map_eq_sum]
          have hd_weight : ∀ d : Fin n → StepKey s,
              ((νbg.map fun q ↦ (q r).1.2.2) d).toReal =
                ((Fintype.card (Fin n → StepKey s) : ℝ))⁻¹ := fun d ↦ by
            have htr := congrArg ENNReal.toReal (hmarg_bg bg d)
            rw [ENNReal.toReal_mul, hkeys_unif d] at htr
            exact mul_left_cancel₀ (ENNReal.toReal_pos (hbg_supp bg) (PMF.apply_ne_top _ _)).ne' htr
          have hd_js : ∀ d : Fin n → StepKey s,
              (if (d j).2 then
                  hellingerSq (P_coord d j (d j).1.castSucc (d j).1.castSucc)
                    (P_coord d j (d j).1.castSucc (d j).1.succ)
                else
                  hellingerSq (P_coord d j (d j).1.castSucc (d j).1.succ)
                    (P_coord d j (d j).1.succ (d j).1.succ)) / (2 * Real.log 2) ≤
              mutualInfo ((conditionalSnd (νbg.map fun q ↦ ((q r).1.2.2, q)) d).map
                fun q ↦ (((q r).2.1 j, (q r).2.2 j), T q)) := by
            intro d
            rw [hcond_bg bg d]
            have hrew : ((conditionalSnd (full.map fun q ↦ ((fun r' ↦ (q r').1), q))
                  (embOf bg d)).map fun q ↦ (((q r).2.1 j, (q r).2.2 j), T q)) =
                ((conditionalSnd (full.map fun q ↦ ((fun r' ↦ (q r').1), q))
                  (embOf bg d)).map fun q r' ↦ (q r').2).map fun xys ↦
                    (((xys r).1 j, (xys r).2 j),
                      p.leaf (fun r' ↦ (xys r').1) (fun r' ↦ (xys r').2)) := by
              rw [PMF.map_comp]; rfl
            rw [hrew, hfull_cond (embOf bg d)]
            have hlaw_pair :
                ((PMF.pi fun r' ↦ instPairLaw s (embOf bg d r')).map fun xys ↦
                  (((xys r).1 j, (xys r).2 j),
                    p.leaf (fun r' ↦ (xys r').1) (fun r' ↦ (xys r').2))) =
                (stepLaw s (d j)).bind fun ab ↦ (P_coord d j ab.1 ab.2).map (ab, ·) := by
              ext ⟨⟨a, b⟩, ℓ⟩
              rw [PMF.map_apply, tsum_fintype, bind_map_prodMk_apply]
              dsimp [P_coord, coordTranscriptLaw]
              rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
              let eXY : (Fin t → (Fin n → Fin (s + 1)) × (Fin n → Fin (s + 1))) ≃
                  (Fin t → Fin n → Fin (s + 1)) × (Fin t → Fin n → Fin (s + 1)) :=
                ⟨fun xys ↦ (fun r' ↦ (xys r').1, fun r' ↦ (xys r').2),
                 fun xy r' ↦ (xy.1 r', xy.2 r'), fun _ ↦ rfl, fun _ ↦ rfl⟩
              have hsum_eXY := Fintype.sum_equiv eXY
                (fun xys ↦ if ((a, b), ℓ) = (((xys r).1 j, (xys r).2 j),
                    p.leaf (fun r' ↦ (xys r').1) (fun r' ↦ (xys r').2)) then
                  ∏ i, (instPairLaw s (embOf bg d i)) (xys i) else 0)
                (fun xy ↦
                  if ((a, b), ℓ) = ((xy.1 r j, xy.2 r j), p.leaf xy.1 xy.2) then
                    (PMF.pi fun r' ↦ PMF.pi (coordLawA s (embOf bg d r'))) xy.1 *
                    (PMF.pi fun r' ↦ PMF.pi (coordLawB s (embOf bg d r'))) xy.2
                  else 0)
                (fun xys ↦ by
                  dsimp only [eXY, Equiv.coe_fn_mk]
                  simp only [pi_apply, instPairLaw, bind_map_prodMk_apply]
                  rw [← Finset.prod_mul_distrib])
              refine (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl).trans
                (hsum_eXY.trans ?_)
              rw [Fintype.sum_prod_type, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [bind_map_prodMk_apply, stepLaw, bind_map_prodMk_apply]
              by_cases hℓ : ℓ = p.leaf x y
              · by_cases ha : a = x r j
                · by_cases hb : b = y r j
                  · subst ha; subst hb; subst hℓ
                    simp only [↓reduceIte, pi_apply]
                    have hA : stepLawA s (d j) (x r j) *
                        (∏ r', ∏ j', (if r' = r ∧ j' = j then PMF.pure (x r j)
                          else coordLawA s (embOf bg d r') j') (x r' j')) =
                        ∏ r', ∏ j', coordLawA s (embOf bg d r') j' (x r' j') := by
                      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
                        ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
                      have hr1 : ∏ r' ∈ Finset.univ.erase r, ∏ j',
                          (if r' = r ∧ j' = j then PMF.pure (x r j)
                            else coordLawA s (embOf bg d r') j') (x r' j') =
                          ∏ r' ∈ Finset.univ.erase r,
                            ∏ j', coordLawA s (embOf bg d r') j' (x r' j') :=
                        Finset.prod_congr rfl fun r' hr' ↦ Finset.prod_congr rfl fun j' _ ↦ by
                          simp [(Finset.mem_erase.mp hr').1]
                      rw [hr1, ← mul_assoc]; congr 1
                      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
                        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
                      have hr2 : ∏ j' ∈ Finset.univ.erase j,
                          (if r = r ∧ j' = j then PMF.pure (x r j)
                            else coordLawA s (embOf bg d r) j') (x r j') =
                          ∏ j' ∈ Finset.univ.erase j, coordLawA s (embOf bg d r) j' (x r j') :=
                        Finset.prod_congr rfl fun j' hj' ↦ by simp [(Finset.mem_erase.mp hj').1]
                      rw [hr2]; simp [embOf, coordLawA, hm0]
                    have hB : stepLawB s (d j) (y r j) *
                        (∏ r', ∏ j', (if r' = r ∧ j' = j then PMF.pure (y r j)
                          else coordLawB s (embOf bg d r') j') (y r' j')) =
                        ∏ r', ∏ j', coordLawB s (embOf bg d r') j' (y r' j') := by
                      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
                        ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
                      have hr1 : ∏ r' ∈ Finset.univ.erase r, ∏ j',
                          (if r' = r ∧ j' = j then PMF.pure (y r j)
                            else coordLawB s (embOf bg d r') j') (y r' j') =
                          ∏ r' ∈ Finset.univ.erase r,
                            ∏ j', coordLawB s (embOf bg d r') j' (y r' j') :=
                        Finset.prod_congr rfl fun r' hr' ↦ Finset.prod_congr rfl fun j' _ ↦ by
                          simp [(Finset.mem_erase.mp hr').1]
                      rw [hr1, ← mul_assoc]; congr 1
                      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
                        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
                      have hr2 : ∏ j' ∈ Finset.univ.erase j,
                          (if r = r ∧ j' = j then PMF.pure (y r j)
                            else coordLawB s (embOf bg d r) j') (y r j') =
                          ∏ j' ∈ Finset.univ.erase j, coordLawB s (embOf bg d r) j' (y r j') :=
                        Finset.prod_congr rfl fun j' hj' ↦ by simp [(Finset.mem_erase.mp hj').1]
                      rw [hr2]; simp [embOf, coordLawB, hm0]
                    rw [← hA, ← hB]; ring
                  · simp only [hℓ, Prod.mk.injEq, ha, hb, and_false, false_and, ↓reduceIte]
                    have hz : (PMF.pi fun r' ↦ PMF.pi fun j' ↦
                        if r' = r ∧ j' = j then PMF.pure b else coordLawB s (embOf bg d r') j') y =
                        0 := by
                      rw [pi_apply]; refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
                      rw [pi_apply]
                      exact Finset.prod_eq_zero (Finset.mem_univ j)
                        (by simp [PMF.pure_apply, Ne.symm hb])
                    simp [hz]
                · simp only [hℓ, Prod.mk.injEq, ha, false_and, ↓reduceIte]
                  have hz : (PMF.pi fun r' ↦ PMF.pi fun j' ↦
                      if r' = r ∧ j' = j then PMF.pure a else coordLawA s (embOf bg d r') j') x =
                      0 := by
                    rw [pi_apply]; refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
                    rw [pi_apply]
                    exact Finset.prod_eq_zero (Finset.mem_univ j)
                      (by simp [PMF.pure_apply, Ne.symm ha])
                  simp [hz]
              · simp [hℓ]
            rw [hlaw_pair]
            rcases hd_eq : d j with ⟨u, dir⟩
            have hne : u.castSucc ≠ u.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
            cases dir
            · simp only [Bool.false_eq_true, ↓reduceIte]
              let e : Bool → Fin (s + 1) × Fin (s + 1) :=
                fun c ↦ (if c then u.succ else u.castSucc, u.succ)
              have he : Function.Injective e := fun c1 c2 h ↦ by
                cases c1 <;> cases c2 <;> simp [e, hne, hne.symm] at h ⊢
              have hmix : ((stepLaw s (u, false)).bind fun ab ↦
                    (P_coord d j ab.1 ab.2).map (ab, ·)) =
                  (unifBitMixture (P_coord d j u.succ u.succ)
                    (P_coord d j u.castSucc u.succ)).map (Prod.map e id) := by
                have hmp : ∀ a : Fin (s + 1),
                    (PMF.pure u.succ).map (a, ·) = PMF.pure (a, u.succ) := by
                  intro a; ext ⟨x, y⟩; simp [PMF.pure_apply]
                dsimp [stepLaw, stepLawA, stepLawB]; rw [unifBitMixture_eq_bind]
                simp only [hmp, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp]
                congr 1; funext c; cases c <;> simp [e, Function.comp_def]
              rw [hmix, mutualInfo_map_prodMap_fst _ he, hellingerSq_comm]
              have hjs := hellingerSq_le_two_mul_log_two_mul_mutualInfo
                (P_coord d j u.succ u.succ) (P_coord d j u.castSucc u.succ)
              rw [div_le_iff₀ (mul_pos (by norm_num) (Real.log_pos (by norm_num)))]; linarith
            · simp only [↓reduceIte]
              let e : Bool → Fin (s + 1) × Fin (s + 1) :=
                fun c ↦ (u.castSucc, if c then u.succ else u.castSucc)
              have he : Function.Injective e := fun c1 c2 h ↦ by
                cases c1 <;> cases c2 <;> simp [e, hne, hne.symm] at h ⊢
              have hmix : ((stepLaw s (u, true)).bind fun ab ↦
                    (P_coord d j ab.1 ab.2).map (ab, ·)) =
                  (unifBitMixture (P_coord d j u.castSucc u.succ)
                    (P_coord d j u.castSucc u.castSucc)).map (Prod.map e id) := by
                dsimp [stepLaw, stepLawA, stepLawB]; rw [unifBitMixture_eq_bind]
                simp only [PMF.pure_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp]
                congr 1; funext c; cases c <;> simp [e, Function.comp_def]
              rw [hmix, mutualInfo_map_prodMap_fst _ he, hellingerSq_comm]
              have hjs := hellingerSq_le_two_mul_log_two_mul_mutualInfo
                (P_coord d j u.castSucc u.succ) (P_coord d j u.castSucc u.castSucc)
              rw [div_le_iff₀ (mul_pos (by norm_num) (Real.log_pos (by norm_num)))]; linarith
          simp_rw [hd_weight]; rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          let eD : (Fin n → StepKey s) ≃ ({ j' : Fin n // j' ≠ j } → StepKey s) × StepKey s :=
            { toFun := fun d ↦ (fun j' ↦ d j'.1, d j)
              invFun := fun q j' ↦ if h : j' = j then q.2 else q.1 ⟨j', h⟩
              left_inv := fun d ↦ funext fun j' ↦ by by_cases h : j' = j <;> simp [h]
              right_inv := fun ⟨f, k⟩ ↦ Prod.ext (funext fun ⟨j', hj'⟩ ↦ by simp [hj']) (by simp) }
          refine le_trans ?_ (Finset.sum_le_sum fun d _ ↦ hd_js d)
          rw [Fintype.sum_equiv eD
                (fun d ↦ hellingerSq (P_coord d j 0 (Fin.last s))
                  (P_coord d j (Fin.last s) (Fin.last s)) / (20 * (s : ℝ) ^ 2 * Real.log 2))
                (fun q ↦ hellingerSq (P_coord (eD.symm q) j 0 (Fin.last s))
                  (P_coord (eD.symm q) j (Fin.last s) (Fin.last s)) /
                  (20 * (s : ℝ) ^ 2 * Real.log 2))
                (fun d ↦ by simp),
              Fintype.sum_prod_type,
              Fintype.sum_equiv eD
                (fun d ↦ (if (d j).2 then
                    hellingerSq (P_coord d j (d j).1.castSucc (d j).1.castSucc)
                      (P_coord d j (d j).1.castSucc (d j).1.succ)
                  else
                    hellingerSq (P_coord d j (d j).1.castSucc (d j).1.succ)
                      (P_coord d j (d j).1.succ (d j).1.succ)) / (2 * Real.log 2))
                (fun q ↦ (if (eD.symm q j).2 then
                    hellingerSq (P_coord (eD.symm q) j (eD.symm q j).1.castSucc
                      (eD.symm q j).1.castSucc)
                      (P_coord (eD.symm q) j (eD.symm q j).1.castSucc (eD.symm q j).1.succ)
                  else
                    hellingerSq (P_coord (eD.symm q) j (eD.symm q j).1.castSucc
                      (eD.symm q j).1.succ)
                      (P_coord (eD.symm q) j (eD.symm q j).1.succ (eD.symm q j).1.succ)) /
                  (2 * Real.log 2))
                (fun d ↦ by simp),
              Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun drest _ ↦ ?_
          let d0 : Fin n → StepKey s := eD.symm (drest, (⟨0, hs1⟩, false))
          have hinv_eq : ∀ k : StepKey s,
              P_coord (eD.symm (drest, k)) j = P_coord d0 j := fun k ↦ by
            have hupd : eD.symm (drest, k) = Function.update d0 j k := funext fun j' ↦ by
              dsimp [eD, d0, Function.update]; by_cases h : j' = j <;> simp [h]
            rw [hupd]; funext a b; exact hP_indep d0 j k a b
          have hLHS : ∑ k : StepKey s,
              hellingerSq (P_coord (eD.symm (drest, k)) j 0 (Fin.last s))
                (P_coord (eD.symm (drest, k)) j (Fin.last s) (Fin.last s)) /
                (20 * (s : ℝ) ^ 2 * Real.log 2) =
              hellingerSq (P_coord d0 j 0 (Fin.last s)) (P_coord d0 j (Fin.last s) (Fin.last s)) /
                (10 * (s : ℝ) * Real.log 2) := by
            simp_rw [hinv_eq]
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              show (Fintype.card (StepKey s) : ℝ) = 2 * (s : ℝ) by simp [StepKey]; ring]
            have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
            have hlog_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
            field_simp [hs_pos.ne', hlog_pos.ne']; ring
          have hRHS : ∑ k : StepKey s,
              (if (eD.symm (drest, k) j).2 then
                  hellingerSq (P_coord (eD.symm (drest, k)) j (eD.symm (drest, k) j).1.castSucc
                    (eD.symm (drest, k) j).1.castSucc)
                    (P_coord (eD.symm (drest, k)) j (eD.symm (drest, k) j).1.castSucc
                      (eD.symm (drest, k) j).1.succ)
                else
                  hellingerSq (P_coord (eD.symm (drest, k)) j (eD.symm (drest, k) j).1.castSucc
                    (eD.symm (drest, k) j).1.succ)
                    (P_coord (eD.symm (drest, k)) j (eD.symm (drest, k) j).1.succ
                      (eD.symm (drest, k) j).1.succ)) / (2 * Real.log 2) =
              (∑ u : Fin s,
                (hellingerSq (P_coord d0 j u.castSucc u.succ) (P_coord d0 j u.succ u.succ) +
                  hellingerSq (P_coord d0 j u.castSucc u.castSucc)
                    (P_coord d0 j u.castSucc u.succ))) / (2 * Real.log 2) := by
            simp_rw [hinv_eq, ← Finset.sum_div]; congr 1
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun u _ ↦ by
              rw [Fintype.sum_bool]
              simp only [eD, Equiv.coe_fn_symm_mk, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
              exact add_comm _ _
          rw [hLHS, hRHS]
          have hst := staircase_hellingerSq_le (P_coord d0 j)
            (coordTranscriptLaw_cut_and_paste p (embOf bg d0) r j)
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
        dsimp [P_coord]; field_simp [hn_pos.ne', hlog_pos.ne', hs_pos.ne']
      · simp only [hm0, ↓reduceIte, mul_zero, Finset.sum_const_zero, mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (condMutualInfo_nonneg _)
    have hsum_bg := Finset.sum_le_sum (s := Finset.univ) fun bg _ ↦ hbg_ge bg
    rw [← Finset.mul_sum] at hsum_bg
    refine le_trans ?_ hsum_bg
    apply le_of_eq; congr 1; dsimp [instAvgHsq]
    exact (Fintype.sum_equiv eKey
      (fun ks ↦ (keysLaw ks).toReal * if (ks r).1 = 0 then
        (n : ℝ)⁻¹ * ∑ j : Fin n,
          hellingerSq (coordTranscriptLaw p ks r j 0 (Fin.last s))
            (coordTranscriptLaw p ks r j (Fin.last s) (Fin.last s)) else 0)
      (fun q ↦ (keysLaw (embOf q.1 q.2)).toReal * if q.1.2.1 = 0 then
        (n : ℝ)⁻¹ * ∑ j : Fin n,
          hellingerSq (coordTranscriptLaw p (embOf q.1 q.2) r j 0 (Fin.last s))
            (coordTranscriptLaw p (embOf q.1 q.2) r j (Fin.last s) (Fin.last s)) else 0)
      fun ks ↦ by
        have hback : embOf (eKey ks).1 (eKey ks).2 = ks := eKey.left_inv ks
        rw [hback]; rfl).trans (Fintype.sum_prod_type _)
  -- Apply shared `mode_reweight_sum_hsq_ge`!
  let errAt : Fin t → (Fin t → InstKey n s) → ℝ := fun r ks ↦
    ((PMF.pi fun r' ↦ instPairLaw s (ks r')).toOuterMeasure
      {xys | p.run (fun r' ↦ (xys r').1) (fun r' ↦ (xys r').2) r ≠ decide ((ks r).1 = 2)}).toReal
  have hdist_step : ∀ (r : Fin t) (ks : Fin t → InstKey n s) (j : Fin n), (ks r).1 = 0 →
      1 - errAt r (Function.update ks r (1, j, (ks r).2.2)) -
          errAt r (Function.update ks r (2, j, (ks r).2.2)) ≤
        Real.sqrt 2 * hellingerDist (coordTranscriptLaw p ks r j 0 (Fin.last s))
          (coordTranscriptLaw p ks r j (Fin.last s) (Fin.last s)) := by
    intro r ks j hkr0
    let p1 := coordTranscriptLaw p ks r j (Fin.last s) (Fin.last s)
    let p2 := coordTranscriptLaw p ks r j 0 (Fin.last s)
    have hlaw_upd : ∀ (m : Fin 3) (a b : Fin (s + 1)),
        (m = 1 → a = Fin.last s ∧ b = Fin.last s) → (m = 2 → a = 0 ∧ b = Fin.last s) → m ≠ 0 →
        (PMF.pi fun r' ↦ instPairLaw s (Function.update ks r (m, j, (ks r).2.2) r')).map
            (fun xys ↦ (fun r' ↦ (xys r').1, fun r' ↦ (xys r').2)) =
          (PMF.pi fun r' ↦ PMF.pi fun j' ↦
            if r' = r ∧ j' = j then PMF.pure a else coordLawA s (ks r') j').bind fun x ↦
          (PMF.pi fun r' ↦ PMF.pi fun j' ↦
            if r' = r ∧ j' = j then PMF.pure b else coordLawB s (ks r') j').map (x, ·) := by
      intro m a b hm1 hm2 hm0
      ext ⟨x, y⟩
      rw [PMF.map_apply, tsum_fintype, bind_map_prodMk_apply]
      let eXY : (Fin t → (Fin n → Fin (s + 1)) × (Fin n → Fin (s + 1))) ≃
          (Fin t → Fin n → Fin (s + 1)) × (Fin t → Fin n → Fin (s + 1)) :=
        ⟨fun xys ↦ (fun r' ↦ (xys r').1, fun r' ↦ (xys r').2), fun xy r' ↦ (xy.1 r', xy.2 r'),
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hsum_eXY := Fintype.sum_equiv eXY
        (fun xys ↦ if (x, y) = (fun r' ↦ (xys r').1, fun r' ↦ (xys r').2) then
          (PMF.pi fun r' ↦ instPairLaw s (Function.update ks r (m, j, (ks r).2.2) r')) xys
          else 0)
        (fun xy ↦
          if (x, y) = xy then
            (PMF.pi fun r' ↦ PMF.pi (coordLawA s (Function.update ks r (m, j, (ks r).2.2) r')))
              xy.1 *
            (PMF.pi fun r' ↦ PMF.pi (coordLawB s (Function.update ks r (m, j, (ks r).2.2) r')))
              xy.2
          else 0)
        (fun xys ↦ by
          dsimp only [eXY, Equiv.coe_fn_mk]
          simp only [pi_apply, instPairLaw, bind_map_prodMk_apply]
          rw [← Finset.prod_mul_distrib])
      refine (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl).trans (hsum_eXY.trans ?_)
      rw [Finset.sum_ite_eq Finset.univ (x, y)]
      simp only [Finset.mem_univ, ↓reduceIte]
      rcases (by omega : m.val = 0 ∨ m.val = 1 ∨ m.val = 2) with h0 | h1 | h2
      · exact (hm0 (Fin.ext h0)).elim
      · have hm' : m = 1 := Fin.ext h1; subst hm'; obtain ⟨rfl, rfl⟩ := hm1 rfl
        congr 1 <;> (
          simp only [pi_apply]
          refine Finset.prod_congr rfl fun r' _ ↦ Finset.prod_congr rfl fun j' _ ↦ ?_
          by_cases hr' : r' = r
          · subst hr'; by_cases hj' : j' = j <;> simp [hj', coordLawA, coordLawB, hkr0]
          · simp [hr'])
      · have hm' : m = 2 := Fin.ext h2; subst hm'; obtain ⟨rfl, rfl⟩ := hm2 rfl
        congr 1 <;> (
          simp only [pi_apply]
          refine Finset.prod_congr rfl fun r' _ ↦ Finset.prod_congr rfl fun j' _ ↦ ?_
          by_cases hr' : r' = r
          · subst hr'; by_cases hj' : j' = j <;> simp [hj', coordLawA, coordLawB, hkr0]
          · simp [hr'])
    let S : Set (Fin p.leafCount) := {ℓ | p.leafOutput ℓ r = true}
    have hp1_err : errAt r (Function.update ks r (1, j, (ks r).2.2)) =
        (p1.toOuterMeasure S).toReal := by
      dsimp [errAt, p1, coordTranscriptLaw, S]
      congr 1; rw [PMF.toOuterMeasure_map_apply,
        ← hlaw_upd 1 (Fin.last s) (Fin.last s) (fun _ ↦ ⟨rfl, rfl⟩)
          (fun h ↦ by cases h) (fun h ↦ by cases h),
        PMF.toOuterMeasure_map_apply]
      congr 1; ext xys; simp [p.run_eq_leafOutput_leaf]
    have hp2_err : errAt r (Function.update ks r (2, j, (ks r).2.2)) =
        (p2.toOuterMeasure Sᶜ).toReal := by
      dsimp [errAt, p2, coordTranscriptLaw, S]
      congr 1; rw [PMF.toOuterMeasure_map_apply,
        ← hlaw_upd 2 0 (Fin.last s) (fun h ↦ by cases h)
          (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by cases h),
        PMF.toOuterMeasure_map_apply]
      congr 1; ext xys; simp [p.run_eq_leafOutput_leaf]
    rw [hp1_err, hp2_err]
    exact (one_sub_err_le_dist p1 p2 S).trans (dist_le_sqrt_two_mul_hellingerDist p2 p1)
  have havg_err :
      ((t : ℝ)⁻¹ * ∑ r : Fin t, ∑ ks : Fin t → InstKey n s, (keysLaw ks).toReal * errAt r ks) ≤
        1 - (1 - δ) * γ := by
    let Good := {q : Fin t → InstKey n s × ((Fin n → Fin (s + 1)) × (Fin n → Fin (s + 1))) |
      MultiGapInfinityUniqueRel t n s γ
        (multiBoxToInt fun r ↦ (q r).2.1) (multiBoxToInt fun r ↦ (q r).2.2)
        (p.run (fun r ↦ (q r).2.1) (fun r ↦ (q r).2.2))}
    have hgood_ge : 1 - δ ≤ (full.toOuterMeasure Good).toReal := by
      have hcompl := toOuterMeasure_toReal_add_compl full Good
      have herr_eq : (full.toOuterMeasure Goodᶜ).toReal ≤ δ := by
        have hrew : full.toOuterMeasure Goodᶜ =
            (full.map fun q ↦ ((fun r ↦ (q r).2.1), (fun r ↦ (q r).2.2))).toOuterMeasure
              {xy | ¬ MultiGapInfinityUniqueRel t n s γ (multiBoxToInt xy.1) (multiBoxToInt xy.2)
                (p.run xy.1 xy.2)} := by
          rw [PMF.toOuterMeasure_map_apply]; rfl
        rw [hrew]; exact hdist
      linarith
    have hcorr_eq :
        ∑ q : Fin t → InstKey n s × ((Fin n → Fin (s + 1)) × (Fin n → Fin (s + 1))),
          (full q).toReal *
          (((Finset.univ.filter fun r : Fin t ↦
            p.run (fun r' ↦ (q r').2.1) (fun r' ↦ (q r').2.2) r =
              decide ((q r).1.1 = 2)).card : ℝ) / (t : ℝ)) =
        1 - (t : ℝ)⁻¹ * ∑ r : Fin t, ∑ ks : Fin t → InstKey n s,
          (keysLaw ks).toReal * errAt r ks := by
      have hpt : ∀ q : Fin t → InstKey n s × ((Fin n → Fin (s + 1)) × (Fin n → Fin (s + 1))),
          (((Finset.univ.filter fun r : Fin t ↦
            p.run (fun r' ↦ (q r').2.1) (fun r' ↦ (q r').2.2) r =
              decide ((q r).1.1 = 2)).card : ℝ) / (t : ℝ)) =
          1 - (t : ℝ)⁻¹ * ∑ r : Fin t,
            (if p.run (fun r' ↦ (q r').2.1) (fun r' ↦ (q r').2.2) r ≠
                decide ((q r).1.1 = 2) then (1 : ℝ) else 0) := fun q ↦ by
        have hsum1 : ((Finset.univ.filter fun r : Fin t ↦
              p.run (fun r' ↦ (q r').2.1) (fun r' ↦ (q r').2.2) r =
                decide ((q r).1.1 = 2)).card : ℝ) +
            ∑ r : Fin t, (if p.run (fun r' ↦ (q r').2.1) (fun r' ↦ (q r').2.2) r ≠
                decide ((q r).1.1 = 2) then (1 : ℝ) else 0) = (t : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hc : (Finset.univ.filter fun r : Fin t ↦
              p.run (fun r' ↦ (q r').2.1) (fun r' ↦ (q r').2.2) r ≠ decide ((q r).1.1 = 2)) =
            (Finset.univ.filter fun r : Fin t ↦
              p.run (fun r' ↦ (q r').2.1) (fun r' ↦ (q r').2.2) r = decide ((q r).1.1 = 2))ᶜ := by
            ext r; simp
          rw [hc, ← Nat.cast_add, Finset.card_add_card_compl, Fintype.card_fin]
        have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
        field_simp [ht_pos.ne']; linarith
      simp_rw [hpt, mul_sub, Finset.sum_sub_distrib, mul_one, sum_toReal]
      congr 1
      have hswap : ∑ q : Fin t → InstKey n s × ((Fin n → Fin (s + 1)) × (Fin n → Fin (s + 1))),
          (full q).toReal * ((t : ℝ)⁻¹ * ∑ r : Fin t,
          (if p.run (fun r' ↦ (q r').2.1) (fun r' ↦ (q r').2.2) r ≠ decide ((q r).1.1 = 2)
            then (1 : ℝ) else 0)) =
          (t : ℝ)⁻¹ * ∑ r : Fin t,
            ∑ q : Fin t → InstKey n s × ((Fin n → Fin (s + 1)) × (Fin n → Fin (s + 1))),
            (full q).toReal *
            (if p.run (fun r' ↦ (q r').2.1) (fun r' ↦ (q r').2.2) r ≠ decide ((q r).1.1 = 2)
              then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hswap]; congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hfull_eq : full = keysLaw.bind fun ks ↦
          (PMF.pi fun r' ↦ instPairLaw s (ks r')).map fun xys r' ↦ (ks r', xys r') := by
        dsimp [full, keysLaw, singleInstJoint]; rw [pi_bind]
        refine congrArg (PMF.bind _) (funext fun ks ↦ ?_)
        exact pi_map (fun r' ↦ instPairLaw s (ks r')) (fun r' xy ↦ (ks r', xy))
      have hlhs : ∑ q : Fin t → InstKey n s × ((Fin n → Fin (s + 1)) × (Fin n → Fin (s + 1))),
            (full q).toReal *
            (if p.run (fun r' ↦ (q r').2.1) (fun r' ↦ (q r').2.2) r ≠ decide ((q r).1.1 = 2)
              then (1 : ℝ) else 0) =
          (full.toOuterMeasure {q | p.run (fun r' ↦ (q r').2.1)
            (fun r' ↦ (q r').2.2) r ≠ decide ((q r).1.1 = 2)}).toReal := by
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
        ∑ q, (full q).toReal *
          (((Finset.univ.filter fun r : Fin t ↦
            p.run (fun r' ↦ (q r').2.1) (fun r' ↦ (q r').2.2) r =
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
                      GapInfinityZero (boxToInt (q r).2.1) (boxToInt (q r).2.2)) ∧
                    ((q r).1.1.val = 1 →
                      GapInfinityZero (boxToInt (q r).2.1) (boxToInt (q r).2.2)) ∧
                    ((q r).1.1.val = 2 →
                      GapInfinityOneUnique s (boxToInt (q r).2.1) (boxToInt (q r).2.2)) := by
                  intro r
                  have hqr := (mem_support_pi_iff _ _).mp hq r
                  simp only [singleInstJoint, PMF.mem_support_bind_iff,
                    PMF.mem_support_map_iff] at hqr
                  rcases hqr with ⟨key, _, xy, hxy, heq⟩
                  rcases Prod.mk.inj heq with ⟨hk, hxy'⟩
                  rw [hk, hxy'] at hxy; exact instPairLaw_support_valid hxy
                have hrel := hG fun r ↦ by
                  rcases (by omega : (q r).1.1.val = 0 ∨ (q r).1.1.val = 1 ∨ (q r).1.1.val = 2) with
                    h0 | h1 | h2
                  · exact Or.inl ((hv_r r).1 h0)
                  · exact Or.inl ((hv_r r).2.1 h1)
                  · exact Or.inr ((hv_r r).2.2 h2)
                have hsub : (Finset.univ.filter fun r : Fin t ↦
                    GapInfinityUniqueRel s (boxToInt (q r).2.1) (boxToInt (q r).2.2)
                      (p.run (fun r' ↦ (q r').2.1) (fun r' ↦ (q r').2.2) r)) ⊆
                    (Finset.univ.filter fun r : Fin t ↦
                      p.run (fun r' ↦ (q r').2.1) (fun r' ↦ (q r').2.2) r =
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
  have hsum_hsq_ge := mode_reweight_sum_hsq_ge (K := Fin n → StepKey s) ht hn hγ0 hγ1 hδ0 hη_pos
    errAt (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun r ks j ↦ hellingerDist (coordTranscriptLaw p ks r j 0 (Fin.last s))
      (coordTranscriptLaw p ks r j (Fin.last s) (Fin.last s)))
    hdist_step havg_err
  simp only [hellingerDist_sq] at hsum_hsq_ge
  have hchain : (n : ℝ) / (20 * (s : ℝ) ^ 2 * Real.log 2) * ((α * η ^ 2 / 8) * (t : ℝ)) ≤
      (p.depth : ℝ) := by
    calc (n : ℝ) / (20 * (s : ℝ) ^ 2 * Real.log 2) * ((α * η ^ 2 / 8) * (t : ℝ))
        ≤ (n : ℝ) / (20 * (s : ℝ) ^ 2 * Real.log 2) * ∑ r : Fin t, instAvgHsq r :=
          mul_le_mul_of_nonneg_left hsum_hsq_ge (by
            have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity)
      _ = ∑ r : Fin t, (n : ℝ) / (20 * (s : ℝ) ^ 2 * Real.log 2) * instAvgHsq r := Finset.mul_sum ..
      _ ≤ ∑ r : Fin t, condMutualInfo (full.map fun q ↦ ((fun r' ↦ (q r').1), (q r).2, T q)) :=
          Finset.sum_le_sum fun r _ ↦ hinst_ic r
      _ ≤ condMutualInfo (full.map fun q ↦ ((fun r' ↦ (q r').1), (fun r' ↦ (q r').2), T q)) :=
          houter
      _ ≤ (p.depth : ℝ) := hI_le_depth
  refine le_trans ?_ hchain
  apply le_of_eq; dsimp [α, η]; rw [Nat.cast_mul]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hlog_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  field_simp [hs_pos.ne', hlog_pos.ne']; ring

/-- **Corollary 4.8 (`lem:gap`, `arXiv:2408.08494`, `main.tex:758–761`)**:
Any two-way public-coin protocol solving at least a `γ`-fraction of `t` independent Gap-infinity
instances (of length `n` and gap `s ≥ 2`, even under the unique-hard-coordinate promise) with
error at most `δ` satisfying `2 * (1 - δ) * γ > 1` requires
`((2 * (1 - δ) * γ - 1)³ / (320 * log 2)) * t * n / s²` bits of communication. -/
theorem cor_multi_gap_infinity_lb {t n s d : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) (hs : 2 ≤ s)
    {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hδ0 : 0 ≤ δ) (hη_pos : 0 < 2 * (1 - δ) * γ - 1)
    (π : PublicCoin (Fin t → Fin n → ℤ) (Fin t → Fin n → ℤ) (Fin t → Bool))
    (hsol : π.Solves δ (MultiGapInfinityUniqueRel t n s γ)
      (multiBoxDomain t n s) (multiBoxDomain t n s))
    (hd : π.depth ≤ d) :
    ((2 * (1 - δ) * γ - 1) ^ 3 / (320 * Real.log 2)) *
      (((t * n : ℕ) : ℝ) / (s : ℝ) ^ 2) ≤ (d : ℝ) := by
  have hs1 : 1 ≤ s := by omega
  let η : ℝ := 2 * (1 - δ) * γ - 1
  let α : ℝ := η / 2
  have hα0 : 0 ≤ α := by dsimp [α, η]; linarith
  have hα1 : α ≤ 1 := by dsimp [α, η]; nlinarith
  let πBox : PublicCoin (Fin t → Fin n → Fin (s + 1)) (Fin t → Fin n → Fin (s + 1))
      (Fin t → Bool) := π.map (Protocol.comap multiBoxToInt multiBoxToInt)
  have hsolBox : πBox.Solves δ
      (fun x y z ↦ MultiGapInfinityUniqueRel t n s γ (multiBoxToInt x) (multiBoxToInt y) z)
      Set.univ Set.univ := by
    intro x _ y _
    refine le_trans ?_ (hsol (multiBoxToInt x) (multiBoxToInt_mem_multiBoxDomain x)
      (multiBoxToInt y) (multiBoxToInt_mem_multiBoxDomain y))
    unfold PublicCoin.errorProb Probability.PMF.errorProb
    rw [PMF.toOuterMeasure_map_apply]
    exact le_of_eq (congrArg ENNReal.toReal (congrArg π.toOuterMeasure (Set.ext fun p ↦ by
      simp [Protocol.run_comap])))
  let ν := (PMF.pi fun _ : Fin t ↦ singleInstJoint hn hs1 α hα0 hα1).map
    fun q ↦ ((fun r ↦ (q r).2.1), (fun r ↦ (q r).2.2))
  obtain ⟨pBox, hpBox_supp, hpBox_err⟩ := hsolBox.exists_distributionalError_le ν
    (fun _ _ ↦ ⟨trivial, trivial⟩)
  have hlb := det_multi_gap_infinity_lb ht hn hs hγ0 hγ1 hδ0 hη_pos pBox hpBox_err
  have hdepth_le : pBox.depth ≤ d := by
    rw [PMF.mem_support_map_iff] at hpBox_supp
    obtain ⟨p, hp_supp, rfl⟩ := hpBox_supp
    rw [Protocol.depth_comap]
    exact_mod_cast (PublicCoin.depth_le_depth hp_supp).trans hd
  exact hlb.trans (Nat.cast_le.mpr hdepth_le)

private def protocolMapOutput {X Y Z W : Type*} (f : Z → W) : Protocol X Y Z → Protocol X Y W
  | .output z => .output (f z)
  | .alice send p₀ p₁ => .alice send (protocolMapOutput f p₀) (protocolMapOutput f p₁)
  | .bob send p₀ p₁ => .bob send (protocolMapOutput f p₀) (protocolMapOutput f p₁)

private lemma protocolMapOutput_run {X Y Z W : Type*} (f : Z → W)
    (p : Protocol X Y Z) (x : X) (y : Y) :
    (protocolMapOutput f p).run x y = f (p.run x y) := by
  induction p with
  | output z => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [protocolMapOutput, Protocol.run]; cases send x <;> simp [ih₀, ih₁]
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [protocolMapOutput, Protocol.run]; cases send y <;> simp [ih₀, ih₁]

private lemma protocolMapOutput_depth {X Y Z W : Type*} (f : Z → W) (p : Protocol X Y Z) :
    (protocolMapOutput f p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ => simp [protocolMapOutput, Protocol.depth, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ => simp [protocolMapOutput, Protocol.depth, ih₀, ih₁]

/-- **Theorem 4.7 (`[BJKS04]`, `arXiv:2408.08494`, `main.tex:752–754`)**:
Any two-way public-coin protocol solving Gap-infinity of length `n` and gap `s ≥ 2` on the box
domain `{0, 1, ..., s}^n` (even under the unique-hard-coordinate promise `main.tex:756`) with
error `ε < 1 / 2` requires at least `((1 - 2 * ε)³ / (320 * log 2)) * n / s²` bits of
communication. -/
theorem thm_gap_infinity_lb {n s d : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_lt : ε < 1 / 2)
    (π : PublicCoin (Fin n → ℤ) (Fin n → ℤ) Bool)
    (hsol : π.Solves ε (GapInfinityUniqueRel s) (boxDomain n s) (boxDomain n s))
    (hd : π.depth ≤ d) :
    ((1 - 2 * ε) ^ 3 / (320 * Real.log 2)) * ((n : ℝ) / (s : ℝ) ^ 2) ≤ (d : ℝ) := by
  classical
  let wrap : Protocol (Fin n → ℤ) (Fin n → ℤ) Bool →
      Protocol (Fin 1 → Fin n → ℤ) (Fin 1 → Fin n → ℤ) (Fin 1 → Bool) :=
    fun p ↦ protocolMapOutput (fun z _ ↦ z)
      (Protocol.comap (fun a : Fin 1 → Fin n → ℤ ↦ a 0)
        (fun b : Fin 1 → Fin n → ℤ ↦ b 0) p)
  have hwrap_run : ∀ p a b, (wrap p).run a b = fun _ ↦ p.run (a 0) (b 0) := fun p a b ↦ by
    dsimp [wrap]; rw [protocolMapOutput_run, Protocol.run_comap]
  have hwrap_depth : ∀ p, (wrap p).depth = p.depth := fun p ↦ by
    dsimp [wrap]; rw [protocolMapOutput_depth, Protocol.depth_comap]
  let π1 : PublicCoin (Fin 1 → Fin n → ℤ) (Fin 1 → Fin n → ℤ) (Fin 1 → Bool) := π.map wrap
  have hsol1 : π1.Solves ε (MultiGapInfinityUniqueRel 1 n s 1)
      (multiBoxDomain 1 n s) (multiBoxDomain 1 n s) := by
    intro a ha b hb
    refine le_trans ?_ (hsol (a 0) (fun j ↦ ha 0 j) (b 0) (fun j ↦ hb 0 j))
    unfold PublicCoin.errorProb Probability.PMF.errorProb
    rw [PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (toOuterMeasure_ne_top π _)
      (PMF.toOuterMeasure_mono π fun p ⟨hp, _⟩ ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp ⊢
    intro hgood; apply hp; intro _
    have hmem : (0 : Fin 1) ∈ Finset.univ.filter fun r : Fin 1 ↦
        GapInfinityUniqueRel s (a r) (b r) ((wrap p).run a b r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hwrap_run] using hgood⟩
    simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.one_le_card.mpr ⟨0, hmem⟩)
  have hd1 : π1.depth ≤ d := by
    rw [PublicCoin.depth_le_iff]; intro p1 hp1
    rw [PMF.mem_support_map_iff] at hp1; obtain ⟨p, hp, rfl⟩ := hp1
    rw [hwrap_depth]; exact (PublicCoin.depth_le_depth hp).trans hd
  have hcor := cor_multi_gap_infinity_lb (t := 1) (n := n) (s := s) (d := d)
    le_rfl hn hs (γ := 1) (δ := ε) zero_lt_one le_rfl hε0 (by linarith) π1 hsol1 hd1
  rw [show 2 * (1 - ε) * 1 - 1 = 1 - 2 * ε by ring] at hcor
  simpa using hcor

/-- Explicit `ε = 1 / 10` form of Theorem 4.7 (`main.tex:753`): any protocol solving Gap-infinity
with probability at least `9 / 10` on `{0, 1, ..., s}^n` requires at least `n / (500 * s²)` bits
of communication. -/
theorem thm_gap_infinity_lb_nine_tenths {n s d : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s)
    (π : PublicCoin (Fin n → ℤ) (Fin n → ℤ) Bool)
    (hsol : π.Solves (1 / 10) (GapInfinityRel s) (boxDomain n s) (boxDomain n s))
    (hd : π.depth ≤ d) :
    (n : ℝ) / (500 * (s : ℝ) ^ 2) ≤ (d : ℝ) := by
  have hsolU : π.Solves (1 / 10) (GapInfinityUniqueRel s) (boxDomain n s) (boxDomain n s) := by
    intro a ha b hb
    refine le_trans ?_ (hsol a ha b hb)
    unfold PublicCoin.errorProb Probability.PMF.errorProb
    refine ENNReal.toReal_mono (toOuterMeasure_ne_top π _)
      (PMF.toOuterMeasure_mono π fun p ⟨hp, _⟩ ↦ ?_)
    exact fun h ↦ hp (gapInfinityRel_imp_unique h)
  have h1 := thm_gap_infinity_lb hn hs (ε := 1 / 10) (by norm_num) (by norm_num) π hsolU hd
  refine le_trans ?_ h1
  have hlog : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcoeff : (1 : ℝ) / 500 ≤ (1 - 2 * (1 / 10 : ℝ)) ^ 3 / (320 * Real.log 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have hnn : 0 ≤ (n : ℝ) / (s : ℝ) ^ 2 := by positivity
  calc (n : ℝ) / (500 * (s : ℝ) ^ 2) = (1 / 500 : ℝ) * ((n : ℝ) / (s : ℝ) ^ 2) := by ring
    _ ≤ ((1 - 2 * (1 / 10 : ℝ)) ^ 3 / (320 * Real.log 2)) * ((n : ℝ) / (s : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hcoeff hnn

end Papers.arxiv_2408_08494
end
