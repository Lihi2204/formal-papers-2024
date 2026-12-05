module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sri Tata, "Rank-$N$ Dimer Models on
   Surfaces", arXiv:2408.12066 (v1), https://arxiv.org/abs/2408.12066. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12066.Blowup
public import Papers.arxiv_2408_12066.SurfaceSpin

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Topology.Circle.Degree

/-!
# Geometric Setup and Alternating-Cycle Relative Winding (Section II.B)

Formalizes the geometric vector-field construction along bipartite alternating cycles and face
boundaries from Section II.B (`main.tex:366–404`, Eq. (17), Fig. `vectorFieldKasteleyn.pdf`) and
Section III (`main.tex:498–563`, Lemma `lem:grassmann_equals_winding`, Fig.
`grassmann_equals_wind_ex.pdf`) of Sri Tata, *Rank-$N$ Dimer Models on Surfaces*
(`arXiv:2408.12066v1`):

1. **`PoincareHopf.loopSpinSign` utility lemmas**: `loopSpinSign_natCast`, `loopSpinSign_add_one`,
   `loopSpinSign_sub_one`, and `loopSpinSign_flip_parity`.
2. **Bipartite alternating cycles (`AlternatingCycle`, `BlowupAlternatingCycle`)**: simple
   alternating cycles of length `2m` (`m ≥ 1`) with odd edges in `R` (or `R.liftBlowup N`),
   proving even edges lie outside `R` when `1 < m`.
3. **Section II.B continuous cycle vector field (`sec22CycleVectorField`)**: piecewise-linear
   angle ramp `sec22AngleRamp`, relative direction `sec22RelDir : C(Circle, Circle)`, and
   nowhere-vanishing vector field `sec22CycleVectorField : C(Circle, ℂ)` along `cycleTangent`,
   with exact `PoincareHopf.relativeDirection`, `PoincareHopf.relativeWinding`, untwisted
   specialization `= m`, vertex phase checks (`+i`/`-i`), and `loopSpinSign_relativeWinding_sec22`.
4. **Alternating-cycle wrappers and face even-index theorem**: wrappers on `AlternatingCycle` and
   `BlowupAlternatingCycle`, plus `face_even_singularity_index_of_kasteleyn`.
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv PaperLib TauCeti
open scoped BigOperators ComplexConjugate unitInterval

universe u

/-! ### 1. `PoincareHopf.loopSpinSign` Utility Lemmas -/

section LoopSpinSignUtils

/-- `PoincareHopf.loopSpinSign` of a nonnegative integer winding `m` equals `(-1) ^ (m + 1)`. -/
@[simp]
theorem loopSpinSign_natCast (m : ℕ) :
    PoincareHopf.loopSpinSign (m : ℤ) = (-1 : ℤ) ^ (m + 1) := by
  rw [PoincareHopf.loopSpinSign_def, Int.natAbs_natCast, add_comm 1 m]

/-- Incrementing a loop's relative winding by `1` flips `PoincareHopf.loopSpinSign`. -/
@[simp]
theorem loopSpinSign_add_one (w : ℤ) :
    PoincareHopf.loopSpinSign (w + 1) = -PoincareHopf.loopSpinSign w := by
  rw [PoincareHopf.loopSpinSign_add]
  have h1 : PoincareHopf.loopSpinSign 1 = 1 := by rw [PoincareHopf.loopSpinSign_def]; decide
  rw [h1, mul_one]

/-- Decrementing a loop's relative winding by `1` flips `PoincareHopf.loopSpinSign`. -/
@[simp]
theorem loopSpinSign_sub_one (w : ℤ) :
    PoincareHopf.loopSpinSign (w - 1) = -PoincareHopf.loopSpinSign w := by
  rw [sub_eq_add_neg, PoincareHopf.loopSpinSign_add]
  have h1 : PoincareHopf.loopSpinSign (-1) = 1 := by rw [PoincareHopf.loopSpinSign_def]; decide
  rw [h1, mul_one]

/-- **Sign-flip parity law for `PoincareHopf.loopSpinSign`**: shifting relative winding from
`w` to `w'` by an integer congruent to `k` mod `2` multiplies `loopSpinSign` by `(-1)^k.natAbs`.
-/
theorem loopSpinSign_flip_parity {w w' k : ℤ} (hk : Even (w' - w - k)) :
    PoincareHopf.loopSpinSign w' = (-1 : ℤ) ^ k.natAbs * PoincareHopf.loopSpinSign w := by
  have heq := PoincareHopf.loopSpinSign_eq_of_sub_eq_even hk
    (Or.inl (by ring : w' - (w + k) = w' - w - k))
  rw [heq, PoincareHopf.loopSpinSign_add, mul_comm, PoincareHopf.loopSpinSign_def k,
    add_comm 1 k.natAbs, pow_add, pow_one]
  ring

end LoopSpinSignUtils

/-! ### 2. Bipartite Alternating Cycles -/

section AlternatingCycles

private lemma mod_succ_ne_self {m : ℕ} (hm : 1 < m) (k : Fin m) : (k.1 + 1) % m ≠ k.1 := by
  by_cases hlt : k.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have heq : k.1 + 1 = m := by omega
    rw [heq, Nat.mod_self]; omega

/-- Simple alternating cycle `w_0 → b_0 → w_1 → b_1 → ⋯ → w_{m-1} → b_{m-1} → w_0` of `2m`
edges (`m ≥ 1`) in `Γ` whose odd edges belong to the reference dimer cover `R`. -/
@[ext]
structure AlternatingCycle (Γ : BipartiteRibbonGraph.{u}) (R : DimerCover Γ) (m : ℕ) where
  /-- Half-length `m ≥ 1`. -/
  pos : 1 ≤ m
  /-- Black vertices along the cycle. -/
  blackVert : Fin m → Γ.B
  /-- White vertices along the cycle. -/
  whiteVert : Fin m → Γ.W
  /-- Injectivity at black vertices. -/
  black_inj : Function.Injective blackVert
  /-- Injectivity at white vertices. -/
  white_inj : Function.Injective whiteVert
  /-- Odd edges `(w_k, b_k)` belonging to `R`. -/
  oddEdge : Fin m → Γ.E
  /-- Even edges `(b_k, w_{k+1})`. -/
  evenEdge : Fin m → Γ.E
  /-- Every odd edge lies in `R.edges`. -/
  odd_mem : ∀ k : Fin m, oddEdge k ∈ R.edges
  /-- Black endpoint of `oddEdge k`. -/
  blackEnd_odd : ∀ k : Fin m, Γ.blackEnd (oddEdge k) = blackVert k
  /-- White endpoint of `oddEdge k`. -/
  whiteEnd_odd : ∀ k : Fin m, Γ.whiteEnd (oddEdge k) = whiteVert k
  /-- Black endpoint of `evenEdge k`. -/
  blackEnd_even : ∀ k : Fin m, Γ.blackEnd (evenEdge k) = blackVert k
  /-- White endpoint of `evenEdge k`. -/
  whiteEnd_even : ∀ k : Fin m,
    Γ.whiteEnd (evenEdge k) = whiteVert ⟨(k.1 + 1) % m, Nat.mod_lt _ pos⟩

/-- When `1 < m`, every even edge of an `AlternatingCycle` lies outside `R.edges`. -/
theorem AlternatingCycle.evenEdge_not_mem_of_gt_one {Γ : BipartiteRibbonGraph.{u}}
    {R : DimerCover Γ} {m : ℕ} (hm : 1 < m) (C : AlternatingCycle Γ R m) (k : Fin m) :
    C.evenEdge k ∉ R.edges := by
  intro hmem
  have hev := R.eq_blackEdge_of_mem hmem (C.blackEnd_even k)
  have hod := R.eq_blackEdge_of_mem (C.odd_mem k) (C.blackEnd_odd k)
  have hw := congrArg Γ.whiteEnd (hev.trans hod.symm)
  rw [C.whiteEnd_even k, C.whiteEnd_odd k] at hw
  exact mod_succ_ne_self hm k (congrArg Fin.val (C.white_inj hw))

/-- Simple alternating cycle of `2m` edges (`m ≥ 1`) in the rank-`N` blowup graph of `Γ` whose
odd blowup edges belong to `R.liftBlowup N`. -/
@[ext]
structure BlowupAlternatingCycle (Γ : BipartiteRibbonGraph.{u}) (R : DimerCover Γ)
    (N m : ℕ) where
  /-- Half-length `m ≥ 1`. -/
  pos : 1 ≤ m
  /-- Black blowup vertices along the cycle. -/
  blackVert : Fin m → Γ.B × Fin N
  /-- White blowup vertices along the cycle. -/
  whiteVert : Fin m → Γ.W × Fin N
  /-- Injectivity at black blowup vertices. -/
  black_inj : Function.Injective blackVert
  /-- Injectivity at white blowup vertices. -/
  white_inj : Function.Injective whiteVert
  /-- Odd blowup edges belonging to `R.liftBlowup N`. -/
  oddEdge : Fin m → BlowupEdge Γ N
  /-- Even blowup edges. -/
  evenEdge : Fin m → BlowupEdge Γ N
  /-- Every odd blowup edge lies in `(R.liftBlowup N).edges`. -/
  odd_mem : ∀ k : Fin m, oddEdge k ∈ (R.liftBlowup N).edges
  /-- Black blowup endpoint of `oddEdge k`. -/
  blackEnd_odd : ∀ k : Fin m, (Γ.blackEnd (oddEdge k).1, (oddEdge k).2.1) = blackVert k
  /-- White blowup endpoint of `oddEdge k`. -/
  whiteEnd_odd : ∀ k : Fin m, (Γ.whiteEnd (oddEdge k).1, (oddEdge k).2.2) = whiteVert k
  /-- Black blowup endpoint of `evenEdge k`. -/
  blackEnd_even : ∀ k : Fin m, (Γ.blackEnd (evenEdge k).1, (evenEdge k).2.1) = blackVert k
  /-- White blowup endpoint of `evenEdge k`. -/
  whiteEnd_even : ∀ k : Fin m,
    (Γ.whiteEnd (evenEdge k).1, (evenEdge k).2.2) =
      whiteVert ⟨(k.1 + 1) % m, Nat.mod_lt _ pos⟩

/-- When `1 < m`, every even edge of a `BlowupAlternatingCycle` lies outside
`(R.liftBlowup N).edges`. -/
theorem BlowupAlternatingCycle.evenEdge_not_mem_of_gt_one {Γ : BipartiteRibbonGraph.{u}}
    {R : DimerCover Γ} {N m : ℕ} (hm : 1 < m) (C : BlowupAlternatingCycle Γ R N m)
    (k : Fin m) : C.evenEdge k ∉ (R.liftBlowup N).edges := by
  intro hmem
  have hb_ev := C.blackEnd_even k
  have hb_od := C.blackEnd_odd k
  have hev := (R.liftBlowup N).eq_blackEdge_of_mem hmem
    (congrArg Prod.fst hb_ev) (congrArg Prod.snd hb_ev)
  have hod := (R.liftBlowup N).eq_blackEdge_of_mem (C.odd_mem k)
    (congrArg Prod.fst hb_od) (congrArg Prod.snd hb_od)
  have heq : C.evenEdge k = C.oddEdge k := hev.trans hod.symm
  have hw : (Γ.whiteEnd (C.evenEdge k).1, (C.evenEdge k).2.2) =
      (Γ.whiteEnd (C.oddEdge k).1, (C.oddEdge k).2.2) := by rw [heq]
  rw [C.whiteEnd_even k, C.whiteEnd_odd k] at hw
  exact mod_succ_ne_self hm k (congrArg Fin.val (C.white_inj hw))

end AlternatingCycles

/-! ### 3. Section II.B Continuous Cycle Vector Field on `Circle` -/

section CycleVectorField

/-- Unit-speed tangent field `z ↦ i * z` along `Circle`. -/
noncomputable def cycleTangent : C(Circle, ℂ) := PoincareHopf.circleTangent 1

theorem cycleTangent_def : cycleTangent = PoincareHopf.circleTangent 1 := by rfl

@[simp]
theorem cycleTangent_apply (z : Circle) : cycleTangent z = Complex.I * (z : ℂ) := by
  simp [cycleTangent]

/-- `cycleTangent` is nowhere vanishing on `Circle`. -/
theorem cycleTangent_ne_zero (z : Circle) : cycleTangent z ≠ 0 :=
  PoincareHopf.circleTangent_ne_zero one_ne_zero z

/-- Alternating sequence of Kasteleyn edge signs along `2m` cycle edges. -/
def sec22EdgeSigns {Γ : BipartiteRibbonGraph.{u}} (ε : KasteleynSigning Γ) {m : ℕ}
    (_hm : 1 ≤ m) (eOdd eEven : Fin m → Γ.E) (j : Fin (2 * m)) : ℤˣ :=
  if j.1 % 2 = 0 then ε.sign (eOdd ⟨j.1 / 2, by omega⟩)
  else ε.sign (eEven ⟨j.1 / 2, by omega⟩)

theorem sec22EdgeSigns_def {Γ : BipartiteRibbonGraph.{u}} (ε : KasteleynSigning Γ) {m : ℕ}
    (hm : 1 ≤ m) (eOdd eEven : Fin m → Γ.E) (j : Fin (2 * m)) :
    sec22EdgeSigns ε hm eOdd eEven j =
      if j.1 % 2 = 0 then ε.sign (eOdd ⟨j.1 / 2, by omega⟩)
      else ε.sign (eEven ⟨j.1 / 2, by omega⟩) := by rfl

private lemma sec22EdgeSigns_two_mul {Γ : BipartiteRibbonGraph.{u}} (ε : KasteleynSigning Γ)
    {m : ℕ} (hm : 1 ≤ m) (eOdd eEven : Fin m → Γ.E) (k : Fin m) :
    sec22EdgeSigns ε hm eOdd eEven ⟨2 * k.1, by omega⟩ = ε.sign (eOdd k) := by
  have hmod : (2 * k.1) % 2 = 0 := by omega
  have hdiv : (⟨(2 * k.1) / 2, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
  rw [sec22EdgeSigns_def, ite_eq_left_iff.mpr (fun h ↦ absurd hmod h), hdiv]

private lemma sec22EdgeSigns_two_mul_add_one {Γ : BipartiteRibbonGraph.{u}}
    (ε : KasteleynSigning Γ) {m : ℕ} (hm : 1 ≤ m) (eOdd eEven : Fin m → Γ.E) (k : Fin m) :
    sec22EdgeSigns ε hm eOdd eEven ⟨2 * k.1 + 1, by omega⟩ = ε.sign (eEven k) := by
  have hmod : (2 * k.1 + 1) % 2 ≠ 0 := by omega
  have hdiv : (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
  rw [sec22EdgeSigns_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hmod), hdiv]

/-- Continuous piecewise-linear relative angle function on `unitInterval` rotating by
`s_j * π` on `[j / (2m), (j + 1) / (2m)]` starting at `π / 2`. -/
noncomputable def sec22AngleRamp (m : ℕ) (s : Fin (2 * m) → ℤˣ) (t : I) : ℝ :=
  Real.pi / 2 +
    Real.pi * ∑ j : Fin (2 * m), (s j : ℝ) * max 0 (min 1 (2 * (m : ℝ) * (t : ℝ) - (j.1 : ℝ)))

theorem sec22AngleRamp_def (m : ℕ) (s : Fin (2 * m) → ℤˣ) (t : I) :
    sec22AngleRamp m s t = Real.pi / 2 + Real.pi * ∑ j : Fin (2 * m),
      (s j : ℝ) * max 0 (min 1 (2 * (m : ℝ) * (t : ℝ) - (j.1 : ℝ))) := by rfl

/-- Continuity of `sec22AngleRamp m s`. -/
theorem sec22AngleRamp_continuous (m : ℕ) (s : Fin (2 * m) → ℤˣ) :
    Continuous (sec22AngleRamp m s) := by
  unfold sec22AngleRamp; fun_prop

@[simp]
theorem sec22AngleRamp_zero (m : ℕ) (s : Fin (2 * m) → ℤˣ) :
    sec22AngleRamp m s 0 = Real.pi / 2 := by
  have hcoe : ((0 : I) : ℝ) = 0 := by simp
  have hterm : ∀ j : Fin (2 * m),
      (s j : ℝ) * max 0 (min 1 (2 * (m : ℝ) * ((0 : I) : ℝ) - (j.1 : ℝ))) = 0 := fun j ↦ by
    have hmin : min 1 (2 * (m : ℝ) * ((0 : I) : ℝ) - (j.1 : ℝ)) ≤ 0 := by
      rw [hcoe, mul_zero, zero_sub]
      exact le_trans (min_le_right _ _) (neg_nonpos.mpr (Nat.cast_nonneg j.1))
    rw [max_eq_left hmin, mul_zero]
  simp only [sec22AngleRamp_def, hterm, Finset.sum_const_zero, mul_zero, add_zero]

@[simp]
theorem sec22AngleRamp_one (m : ℕ) (s : Fin (2 * m) → ℤˣ) :
    sec22AngleRamp m s 1 = Real.pi / 2 + Real.pi * ∑ j : Fin (2 * m), (s j : ℝ) := by
  have hcoe : ((1 : I) : ℝ) = 1 := by simp
  have hterm : ∀ j : Fin (2 * m),
      (s j : ℝ) * max 0 (min 1 (2 * (m : ℝ) * ((1 : I) : ℝ) - (j.1 : ℝ))) = (s j : ℝ) :=
    fun j ↦ by
      have hj : (j.1 : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
      rw [hcoe, mul_one, min_eq_left (by linarith : (1 : ℝ) ≤ 2 * (m : ℝ) - (j.1 : ℝ)),
        max_eq_right zero_le_one, mul_one]
  simp only [sec22AngleRamp_def, hterm]

private lemma sum_units_eq_sub_two_mul_card {ι : Type*} (S : Finset ι) (s : ι → ℤˣ) :
    (∑ j ∈ S, (s j : ℝ)) = (S.card : ℝ) - 2 * ((S.filter fun j ↦ s j = -1).card : ℝ) := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun j ↦ s j = -1) (fun j ↦ (s j : ℝ))
  have hneg : (∑ j ∈ S.filter (fun j ↦ s j = -1), (s j : ℝ)) =
      -((S.filter fun j ↦ s j = -1).card : ℝ) := by
    have hc : (∑ j ∈ S.filter (fun j ↦ s j = -1), (s j : ℝ)) =
        ∑ _j ∈ S.filter (fun j ↦ s j = -1), (-1 : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]; simp
    rw [hc, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hpos : (∑ j ∈ S.filter (fun j ↦ ¬ s j = -1), (s j : ℝ)) =
      ((S.filter fun j ↦ ¬ s j = -1).card : ℝ) := by
    have hc : (∑ j ∈ S.filter (fun j ↦ ¬ s j = -1), (s j : ℝ)) =
        ∑ _j ∈ S.filter (fun j ↦ ¬ s j = -1), (1 : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rcases Int.units_eq_one_or (s j) with h1 | h1
        · rw [h1]; simp
        · exact absurd h1 (Finset.mem_filter.mp hj).2
    rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : ((S.filter fun j ↦ s j = -1).card : ℝ) +
      ((S.filter fun j ↦ ¬ s j = -1).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (fun j ↦ s j = -1)
  linarith

/-- Net angle increment `sec22AngleRamp m s 1 - sec22AngleRamp m s 0 = (m - d) * (2 * π)`. -/
theorem sec22AngleRamp_one_sub_zero (m : ℕ) (s : Fin (2 * m) → ℤˣ) :
    sec22AngleRamp m s 1 - sec22AngleRamp m s 0 =
      (((m : ℤ) - ((Finset.univ.filter fun j : Fin (2 * m) ↦ s j = -1).card : ℤ) : ℤ) : ℝ) *
        (2 * Real.pi) := by
  rw [sec22AngleRamp_one, sec22AngleRamp_zero]
  have hsum := sum_units_eq_sub_two_mul_card Finset.univ s
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hsum
  rw [add_sub_cancel_left, hsum, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  ring

/-- `Circle.exp` agrees at `0` and `1` along `sec22AngleRamp m s`. -/
theorem exp_sec22AngleRamp_one_eq_exp_zero (m : ℕ) (s : Fin (2 * m) → ℤˣ) :
    Circle.exp (sec22AngleRamp m s 1) = Circle.exp (sec22AngleRamp m s 0) := by
  refine Circle.exp_eq_exp.mpr ⟨(m : ℤ) -
    ((Finset.univ.filter fun j : Fin (2 * m) ↦ s j = -1).card : ℤ), ?_⟩
  linarith [sec22AngleRamp_one_sub_zero m s]

/-- Closed path in `Circle` tracing `Circle.exp ∘ sec22AngleRamp`. -/
noncomputable def sec22AnglePath (m : ℕ) (s : Fin (2 * m) → ℤˣ) :
    Path (Circle.exp (Real.pi / 2)) (Circle.exp (Real.pi / 2)) where
  toFun t := Circle.exp (sec22AngleRamp m s t)
  continuous_toFun := Circle.exp.continuous.comp (sec22AngleRamp_continuous m s)
  source' := by simp
  target' := by rw [exp_sec22AngleRamp_one_eq_exp_zero, sec22AngleRamp_zero]

@[simp]
theorem sec22AnglePath_apply (m : ℕ) (s : Fin (2 * m) → ℤˣ) (t : I) :
    sec22AnglePath m s t = Circle.exp (sec22AngleRamp m s t) := by rfl

/-- Exact loop degree of `sec22AnglePath m s`. -/
theorem sec22AnglePath_degree (m : ℕ) (s : Fin (2 * m) → ℤˣ) :
    Circle.degree (sec22AnglePath m s) =
      (m : ℤ) - ((Finset.univ.filter fun j : Fin (2 * m) ↦ s j = -1).card : ℤ) :=
  Circle.degree_eq_of_sub_eq (sec22AnglePath m s) (sec22AngleRamp_continuous m s)
    (fun _ ↦ rfl) (sec22AngleRamp_one_sub_zero m s)

/-- Continuous relative-direction map `Circle → Circle` induced by `sec22AnglePath`. -/
noncomputable def sec22RelDir (m : ℕ) (s : Fin (2 * m) → ℤˣ) : C(Circle, Circle) :=
  (sec22AnglePath m s).toCircle

theorem sec22RelDir_def (m : ℕ) (s : Fin (2 * m) → ℤˣ) :
    sec22RelDir m s = (sec22AnglePath m s).toCircle := by rfl

@[simp]
theorem sec22RelDir_unitToCircle (m : ℕ) (s : Fin (2 * m) → ℤˣ) (t : I) :
    sec22RelDir m s (TauCeti.unitToCircle t) = Circle.exp (sec22AngleRamp m s t) := by
  rw [sec22RelDir_def, Path.toCircle_unitToCircle, sec22AnglePath_apply]

/-- Circle mapping degree of `sec22RelDir m s`. -/
theorem circleDegree_sec22RelDir (m : ℕ) (s : Fin (2 * m) → ℤˣ) :
    (sec22RelDir m s).circleDegree =
      (m : ℤ) - ((Finset.univ.filter fun j : Fin (2 * m) ↦ s j = -1).card : ℤ) := by
  rw [sec22RelDir_def, ContinuousMap.circleDegree_toCircle, sec22AnglePath_degree]

/-- Genuine continuous nowhere-vanishing planar vector field on `Circle` along an alternating
`2m`-edge cycle with Kasteleyn signs `ε`. -/
noncomputable def sec22CycleVectorField {Γ : BipartiteRibbonGraph.{u}} (ε : KasteleynSigning Γ)
    {m : ℕ} (hm : 1 ≤ m) (eOdd eEven : Fin m → Γ.E) : C(Circle, ℂ) where
  toFun z := (sec22RelDir m (sec22EdgeSigns ε hm eOdd eEven) z : ℂ) * cycleTangent z
  continuous_toFun :=
    (continuous_subtype_val.comp
      (sec22RelDir m (sec22EdgeSigns ε hm eOdd eEven)).continuous).mul cycleTangent.continuous

theorem sec22CycleVectorField_def {Γ : BipartiteRibbonGraph.{u}} (ε : KasteleynSigning Γ)
    {m : ℕ} (hm : 1 ≤ m) (eOdd eEven : Fin m → Γ.E) :
    sec22CycleVectorField ε hm eOdd eEven =
      ⟨fun z ↦ (sec22RelDir m (sec22EdgeSigns ε hm eOdd eEven) z : ℂ) * cycleTangent z,
        (continuous_subtype_val.comp
          (sec22RelDir m (sec22EdgeSigns ε hm eOdd eEven)).continuous).mul
          cycleTangent.continuous⟩ := by rfl

@[simp]
theorem sec22CycleVectorField_apply {Γ : BipartiteRibbonGraph.{u}} (ε : KasteleynSigning Γ)
    {m : ℕ} (hm : 1 ≤ m) (eOdd eEven : Fin m → Γ.E) (z : Circle) :
    sec22CycleVectorField ε hm eOdd eEven z =
      (sec22RelDir m (sec22EdgeSigns ε hm eOdd eEven) z : ℂ) * cycleTangent z := by rfl

/-- `sec22CycleVectorField` is nowhere vanishing on `Circle`. -/
theorem sec22CycleVectorField_ne_zero {Γ : BipartiteRibbonGraph.{u}} (ε : KasteleynSigning Γ)
    {m : ℕ} (hm : 1 ≤ m) (eOdd eEven : Fin m → Γ.E) (z : Circle) :
    sec22CycleVectorField ε hm eOdd eEven z ≠ 0 :=
  mul_ne_zero (Circle.coe_ne_zero _) (cycleTangent_ne_zero z)

/-- `PoincareHopf.relativeDirection` of `sec22CycleVectorField` equals `sec22RelDir`. -/
theorem relativeDirection_sec22CycleVectorField {Γ : BipartiteRibbonGraph.{u}}
    (ε : KasteleynSigning Γ) {m : ℕ} (hm : 1 ≤ m) (eOdd eEven : Fin m → Γ.E) :
    PoincareHopf.relativeDirection cycleTangent (sec22CycleVectorField ε hm eOdd eEven)
        cycleTangent_ne_zero (sec22CycleVectorField_ne_zero ε hm eOdd eEven) =
      sec22RelDir m (sec22EdgeSigns ε hm eOdd eEven) := by
  ext z
  rw [PoincareHopf.relativeDirection_apply, PoincareHopf.orientedUnitRatio_complex_eq,
    sec22CycleVectorField_apply, Complex.real_smul]
  set r : Circle := sec22RelDir m (sec22EdgeSigns ε hm eOdd eEven) z
  set u : ℂ := cycleTangent z
  have hnorm_u : (‖u‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (cycleTangent_ne_zero z))
  have hnorm_ru : ‖(r : ℂ) * u‖ = ‖u‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
  have hconj : u * starRingEnd ℂ u = (‖u‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [hnorm_ru]; push_cast; rw [mul_assoc (r : ℂ) u (starRingEnd ℂ u), hconj]
  rw [← sq, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero 2 hnorm_u), mul_one]

private lemma card_filter_sec22EdgeSigns_neg_one {Γ : BipartiteRibbonGraph.{u}}
    (ε : KasteleynSigning Γ) {m : ℕ} (hm : 1 ≤ m) (eOdd eEven : Fin m → Γ.E) :
    (Finset.univ.filter fun j : Fin (2 * m) ↦ sec22EdgeSigns ε hm eOdd eEven j = -1).card =
      (Finset.univ.filter fun k : Fin m ↦ ε.sign (eOdd k) = -1).card +
        (Finset.univ.filter fun k : Fin m ↦ ε.sign (eEven k) = -1).card := by
  let S := Finset.univ.filter fun j : Fin (2 * m) ↦ sec22EdgeSigns ε hm eOdd eEven j = -1
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun j : Fin (2 * m) ↦ j.1 % 2 = 0)]
  congr 1
  · refine Finset.card_bij (fun j _ ↦ ⟨j.1 / 2, by omega⟩) (fun j hj ↦ ?_)
      (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun k hk ↦ ?_)
    · obtain ⟨hjS, hjmod⟩ := Finset.mem_filter.mp hj
      have hs := (Finset.mem_filter.mp hjS).2
      rw [sec22EdgeSigns_def, ite_eq_left_iff.mpr (fun h ↦ absurd hjmod h)] at hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
    · have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      have hd : j₁.1 / 2 = j₂.1 / 2 := congrArg Fin.val h
      exact Fin.ext (by omega)
    · refine ⟨⟨2 * k.1, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩
      rw [sec22EdgeSigns_two_mul, (Finset.mem_filter.mp hk).2]
  · refine Finset.card_bij (fun j _ ↦ ⟨j.1 / 2, by omega⟩) (fun j hj ↦ ?_)
      (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun k hk ↦ ?_)
    · obtain ⟨hjS, hjmod⟩ := Finset.mem_filter.mp hj
      have hs := (Finset.mem_filter.mp hjS).2
      rw [sec22EdgeSigns_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hjmod)] at hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
    · have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      have hd : j₁.1 / 2 = j₂.1 / 2 := congrArg Fin.val h
      exact Fin.ext (by omega)
    · refine ⟨⟨2 * k.1 + 1, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩
      rw [sec22EdgeSigns_two_mul_add_one, (Finset.mem_filter.mp hk).2]

/-- **Relative winding formula** for `sec22CycleVectorField`. -/
theorem relativeWinding_sec22CycleVectorField {Γ : BipartiteRibbonGraph.{u}}
    (ε : KasteleynSigning Γ) {m : ℕ} (hm : 1 ≤ m) (eOdd eEven : Fin m → Γ.E) :
    PoincareHopf.relativeWinding cycleTangent (sec22CycleVectorField ε hm eOdd eEven)
        cycleTangent_ne_zero (sec22CycleVectorField_ne_zero ε hm eOdd eEven) =
      (m : ℤ) - ((Finset.univ.filter fun k : Fin m ↦ ε.sign (eOdd k) = -1).card : ℤ) -
        ((Finset.univ.filter fun k : Fin m ↦ ε.sign (eEven k) = -1).card : ℤ) := by
  rw [PoincareHopf.relativeWinding_def, relativeDirection_sec22CycleVectorField,
    circleDegree_sec22RelDir, card_filter_sec22EdgeSigns_neg_one]
  push_cast; ring

/-- Untwisted specialization (`main.tex:545`): when all signs equal `+1`, relative winding is `m`.
-/
theorem relativeWinding_sec22CycleVectorField_untwisted {Γ : BipartiteRibbonGraph.{u}}
    (ε : KasteleynSigning Γ) {m : ℕ} (hm : 1 ≤ m) (eOdd eEven : Fin m → Γ.E)
    (hpos : ∀ k : Fin m, ε.sign (eOdd k) = 1 ∧ ε.sign (eEven k) = 1) :
    PoincareHopf.relativeWinding cycleTangent (sec22CycleVectorField ε hm eOdd eEven)
        cycleTangent_ne_zero (sec22CycleVectorField_ne_zero ε hm eOdd eEven) = (m : ℤ) := by
  rw [relativeWinding_sec22CycleVectorField]
  have h1 : (Finset.univ.filter fun k : Fin m ↦ ε.sign (eOdd k) = -1) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k _ ↦ by rw [(hpos k).1]; decide
  have h2 : (Finset.univ.filter fun k : Fin m ↦ ε.sign (eEven k) = -1) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k _ ↦ by rw [(hpos k).2]; decide
  rw [h1, h2]; simp

private lemma sec22AngleRamp_at_div {m : ℕ} (hm : 1 ≤ m) (s : Fin (2 * m) → ℤˣ)
    {r : ℕ} (t : I) (ht : (t : ℝ) = (r : ℝ) / (2 * (m : ℝ))) :
    sec22AngleRamp m s t = Real.pi / 2 +
      Real.pi * ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j.1 < r), (s j : ℝ) := by
  have hm_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
  have harg : ∀ j : Fin (2 * m), 2 * (m : ℝ) * (t : ℝ) - (j.1 : ℝ) = (r : ℝ) - (j.1 : ℝ) :=
    fun j ↦ by rw [ht, mul_div_cancel₀ _ hm_ne]
  rw [sec22AngleRamp_def]; congr 1; congr 1
  rw [(Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * m) ↦ j.1 < r)
    (fun j ↦ (s j : ℝ) * max 0 (min 1 (2 * (m : ℝ) * (t : ℝ) - (j.1 : ℝ))))).symm]
  have hlt : (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j.1 < r),
      (s j : ℝ) * max 0 (min 1 (2 * (m : ℝ) * (t : ℝ) - (j.1 : ℝ)))) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ j.1 < r), (s j : ℝ) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hjr : (j.1 : ℝ) + 1 ≤ (r : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_filter.mp hj).2
      rw [harg j]; simp [min_eq_left (by linarith : (1 : ℝ) ≤ (r : ℝ) - (j.1 : ℝ))]
  have hge : (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ ¬ j.1 < r),
      (s j : ℝ) * max 0 (min 1 (2 * (m : ℝ) * (t : ℝ) - (j.1 : ℝ)))) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hn : ¬ j.1 < r := (Finset.mem_filter.mp hj).2
      have hjr : (r : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast (by omega : r ≤ j.1)
      rw [harg j, max_eq_left (le_trans (min_le_right _ _) (sub_nonpos.mpr hjr)), mul_zero]
  rw [hlt, hge, add_zero]

private lemma card_filter_lt_fin {n r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.1 < r).card = r := by
  have hcard : (Finset.univ.filter fun j : Fin n ↦ j.1 < r).card =
      (Finset.univ : Finset (Fin r)).card :=
    Finset.card_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := r)) h))
      (fun i _ ↦ ⟨⟨i.1, lt_of_lt_of_le i.isLt hr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
  exact hcard.trans (Finset.card_fin r)

/-- White-vertex direction check (`grassmann_equals_winding_ex.pdf`): at `t = (2k) / (2m)`,
`sec22RelDir` equals `+i = Circle.exp (π / 2)`. -/
theorem sec22RelDir_whiteVertex (m : ℕ) (hm : 1 ≤ m) (s : Fin (2 * m) → ℤˣ) (k : Fin m) :
    sec22RelDir m s (TauCeti.unitToCircle
        ⟨(2 * (k.1 : ℝ)) / (2 * (m : ℝ)),
          unitInterval.div_mem (by positivity) (by positivity)
            (by exact_mod_cast Nat.mul_le_mul_left 2 k.isLt.le)⟩) =
      Circle.exp (Real.pi / 2) := by
  let t : I := ⟨(2 * (k.1 : ℝ)) / (2 * (m : ℝ)),
    unitInterval.div_mem (by positivity) (by positivity)
      (by exact_mod_cast Nat.mul_le_mul_left 2 k.isLt.le)⟩
  let S := Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < 2 * k.1
  have hramp := sec22AngleRamp_at_div hm s (r := 2 * k.1) t (by push_cast; rfl)
  have hsum := sum_units_eq_sub_two_mul_card S s
  rw [card_filter_lt_fin (by omega : 2 * k.1 ≤ 2 * m), Nat.cast_mul, Nat.cast_ofNat] at hsum
  change sec22RelDir m s (TauCeti.unitToCircle t) = _
  rw [sec22RelDir_unitToCircle, hramp, hsum, Circle.exp_eq_exp]
  exact ⟨(k.1 : ℤ) - ((S.filter fun j ↦ s j = -1).card : ℤ), by push_cast; ring⟩

/-- Black-vertex direction check (`grassmann_equals_winding_ex.pdf`): at `t = (2k + 1) / (2m)`,
`sec22RelDir` equals `-i = Circle.exp (-π / 2)`. -/
theorem sec22RelDir_blackVertex (m : ℕ) (hm : 1 ≤ m) (s : Fin (2 * m) → ℤˣ) (k : Fin m) :
    sec22RelDir m s (TauCeti.unitToCircle
        ⟨(2 * (k.1 : ℝ) + 1) / (2 * (m : ℝ)),
          unitInterval.div_mem (by positivity) (by positivity)
            (by exact_mod_cast (by have := k.isLt; omega : 2 * k.1 + 1 ≤ 2 * m))⟩) =
      Circle.exp (-(Real.pi / 2)) := by
  let t : I := ⟨(2 * (k.1 : ℝ) + 1) / (2 * (m : ℝ)),
    unitInterval.div_mem (by positivity) (by positivity)
      (by exact_mod_cast (by have := k.isLt; omega : 2 * k.1 + 1 ≤ 2 * m))⟩
  let S := Finset.univ.filter fun j : Fin (2 * m) ↦ j.1 < 2 * k.1 + 1
  have hramp := sec22AngleRamp_at_div hm s (r := 2 * k.1 + 1) t (by push_cast; rfl)
  have hsum := sum_units_eq_sub_two_mul_card S s
  rw [card_filter_lt_fin (by omega : 2 * k.1 + 1 ≤ 2 * m),
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hsum
  change sec22RelDir m s (TauCeti.unitToCircle t) = _
  rw [sec22RelDir_unitToCircle, hramp, hsum, Circle.exp_eq_exp]
  exact ⟨(k.1 : ℤ) + 1 - ((S.filter fun j ↦ s j = -1).card : ℤ), by push_cast; ring⟩

private lemma prod_kasteleynSign_eq_neg_one_pow {Γ : BipartiteRibbonGraph.{u}}
    (ε : KasteleynSigning Γ) {m : ℕ} (f : Fin m → Γ.E) :
    (∏ k : Fin m, (ε.sign (f k) : ℤ)) =
      (-1 : ℤ) ^ (Finset.univ.filter fun k : Fin m ↦ ε.sign (f k) = -1).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin m ↦ ε.sign (f k) = -1)]
  have h1 : (∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ ε.sign (f k) = -1),
      (ε.sign (f k) : ℤ)) =
      (-1 : ℤ) ^ (Finset.univ.filter fun k : Fin m ↦ ε.sign (f k) = -1).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]; simp
  have h2 : (∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ ε.sign (f k) = -1),
      (ε.sign (f k) : ℤ)) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      rcases Int.units_eq_one_or (ε.sign (f k)) with h | h
      · rw [h]; simp
      · exact absurd h (Finset.mem_filter.mp hk).2
  rw [h1, h2, mul_one]

/-- Spin sign `PoincareHopf.loopSpinSign` of `sec22CycleVectorField`. -/
theorem loopSpinSign_relativeWinding_sec22 {Γ : BipartiteRibbonGraph.{u}}
    (ε : KasteleynSigning Γ) {m : ℕ} (hm : 1 ≤ m) (eOdd eEven : Fin m → Γ.E) :
    PoincareHopf.loopSpinSign
        (PoincareHopf.relativeWinding cycleTangent (sec22CycleVectorField ε hm eOdd eEven)
          cycleTangent_ne_zero (sec22CycleVectorField_ne_zero ε hm eOdd eEven)) =
      (-1 : ℤ) ^ (m + 1) * ∏ k : Fin m, (ε.sign (eEven k) : ℤ) * (ε.sign (eOdd k) : ℤ) := by
  let dOdd := (Finset.univ.filter fun k : Fin m ↦ ε.sign (eOdd k) = -1).card
  let dEven := (Finset.univ.filter fun k : Fin m ↦ ε.sign (eEven k) = -1).card
  have hw := relativeWinding_sec22CycleVectorField ε hm eOdd eEven
  have hev : Even (((m : ℤ) - (dOdd : ℤ) - (dEven : ℤ)) - (m : ℤ) - ((dOdd + dEven : ℕ) : ℤ)) :=
    ⟨-(dOdd : ℤ) - (dEven : ℤ), by push_cast; ring⟩
  have hflip := loopSpinSign_flip_parity (w := (m : ℤ))
    (w' := (m : ℤ) - (dOdd : ℤ) - (dEven : ℤ)) (k := (dOdd + dEven : ℕ)) hev
  rw [hw, hflip, loopSpinSign_natCast, Int.natAbs_natCast, Finset.prod_mul_distrib,
    prod_kasteleynSign_eq_neg_one_pow ε eEven, prod_kasteleynSign_eq_neg_one_pow ε eOdd,
    pow_add, pow_add]
  ring

end CycleVectorField

/-! ### 4. Alternating-Cycle Wrappers and Sec. 2.2 Face Even-Index Theorem -/

section AlternatingCycleWrappers

/-- Genuine `Circle` vector field associated to `C : AlternatingCycle Γ R m` and `ε`. -/
noncomputable def AlternatingCycle.vectorField {Γ : BipartiteRibbonGraph.{u}} {R : DimerCover Γ}
    {m : ℕ} (C : AlternatingCycle Γ R m) (ε : KasteleynSigning Γ) : C(Circle, ℂ) :=
  sec22CycleVectorField ε C.pos C.oddEdge C.evenEdge

theorem AlternatingCycle.vectorField_def {Γ : BipartiteRibbonGraph.{u}} {R : DimerCover Γ}
    {m : ℕ} (C : AlternatingCycle Γ R m) (ε : KasteleynSigning Γ) :
    C.vectorField ε = sec22CycleVectorField ε C.pos C.oddEdge C.evenEdge := by rfl

theorem AlternatingCycle.vectorField_ne_zero {Γ : BipartiteRibbonGraph.{u}} {R : DimerCover Γ}
    {m : ℕ} (C : AlternatingCycle Γ R m) (ε : KasteleynSigning Γ) (z : Circle) :
    C.vectorField ε z ≠ 0 :=
  sec22CycleVectorField_ne_zero ε C.pos C.oddEdge C.evenEdge z

/-- Relative winding of `C.vectorField ε` with respect to `cycleTangent`. -/
noncomputable def AlternatingCycle.relativeWinding {Γ : BipartiteRibbonGraph.{u}}
    {R : DimerCover Γ} {m : ℕ} (C : AlternatingCycle Γ R m) (ε : KasteleynSigning Γ) : ℤ :=
  PoincareHopf.relativeWinding cycleTangent (C.vectorField ε) cycleTangent_ne_zero
    (C.vectorField_ne_zero ε)

theorem AlternatingCycle.relativeWinding_def {Γ : BipartiteRibbonGraph.{u}}
    {R : DimerCover Γ} {m : ℕ} (C : AlternatingCycle Γ R m) (ε : KasteleynSigning Γ) :
    C.relativeWinding ε = PoincareHopf.relativeWinding cycleTangent (C.vectorField ε)
      cycleTangent_ne_zero (C.vectorField_ne_zero ε) := by rfl

theorem AlternatingCycle.relativeWinding_eq {Γ : BipartiteRibbonGraph.{u}} {R : DimerCover Γ}
    {m : ℕ} (C : AlternatingCycle Γ R m) (ε : KasteleynSigning Γ) :
    C.relativeWinding ε = (m : ℤ) -
      ((Finset.univ.filter fun k : Fin m ↦ ε.sign (C.oddEdge k) = -1).card : ℤ) -
      ((Finset.univ.filter fun k : Fin m ↦ ε.sign (C.evenEdge k) = -1).card : ℤ) :=
  relativeWinding_sec22CycleVectorField ε C.pos C.oddEdge C.evenEdge

theorem AlternatingCycle.loopSpinSign_relativeWinding {Γ : BipartiteRibbonGraph.{u}}
    {R : DimerCover Γ} {m : ℕ} (C : AlternatingCycle Γ R m) (ε : KasteleynSigning Γ) :
    PoincareHopf.loopSpinSign (C.relativeWinding ε) = (-1 : ℤ) ^ (m + 1) *
      ∏ k : Fin m, (ε.sign (C.evenEdge k) : ℤ) * (ε.sign (C.oddEdge k) : ℤ) :=
  loopSpinSign_relativeWinding_sec22 ε C.pos C.oddEdge C.evenEdge

/-- Genuine `Circle` vector field associated to `C : BlowupAlternatingCycle Γ R N m` and `ε`. -/
noncomputable def BlowupAlternatingCycle.vectorField {Γ : BipartiteRibbonGraph.{u}}
    {R : DimerCover Γ} {N m : ℕ} (C : BlowupAlternatingCycle Γ R N m)
    (ε : KasteleynSigning Γ) : C(Circle, ℂ) :=
  sec22CycleVectorField ε C.pos (fun k ↦ (C.oddEdge k).1) (fun k ↦ (C.evenEdge k).1)

theorem BlowupAlternatingCycle.vectorField_def {Γ : BipartiteRibbonGraph.{u}}
    {R : DimerCover Γ} {N m : ℕ} (C : BlowupAlternatingCycle Γ R N m)
    (ε : KasteleynSigning Γ) :
    C.vectorField ε =
      sec22CycleVectorField ε C.pos (fun k ↦ (C.oddEdge k).1) (fun k ↦ (C.evenEdge k).1) := by
  rfl

theorem BlowupAlternatingCycle.vectorField_ne_zero {Γ : BipartiteRibbonGraph.{u}}
    {R : DimerCover Γ} {N m : ℕ} (C : BlowupAlternatingCycle Γ R N m)
    (ε : KasteleynSigning Γ) (z : Circle) : C.vectorField ε z ≠ 0 :=
  sec22CycleVectorField_ne_zero ε C.pos (fun k ↦ (C.oddEdge k).1) (fun k ↦ (C.evenEdge k).1) z

/-- Relative winding of `C.vectorField ε` with respect to `cycleTangent` for a blowup cycle. -/
noncomputable def BlowupAlternatingCycle.relativeWinding {Γ : BipartiteRibbonGraph.{u}}
    {R : DimerCover Γ} {N m : ℕ} (C : BlowupAlternatingCycle Γ R N m)
    (ε : KasteleynSigning Γ) : ℤ :=
  PoincareHopf.relativeWinding cycleTangent (C.vectorField ε) cycleTangent_ne_zero
    (C.vectorField_ne_zero ε)

theorem BlowupAlternatingCycle.relativeWinding_def {Γ : BipartiteRibbonGraph.{u}}
    {R : DimerCover Γ} {N m : ℕ} (C : BlowupAlternatingCycle Γ R N m)
    (ε : KasteleynSigning Γ) :
    C.relativeWinding ε = PoincareHopf.relativeWinding cycleTangent (C.vectorField ε)
      cycleTangent_ne_zero (C.vectorField_ne_zero ε) := by rfl

theorem BlowupAlternatingCycle.relativeWinding_eq {Γ : BipartiteRibbonGraph.{u}}
    {R : DimerCover Γ} {N m : ℕ} (C : BlowupAlternatingCycle Γ R N m)
    (ε : KasteleynSigning Γ) :
    C.relativeWinding ε = (m : ℤ) -
      ((Finset.univ.filter fun k : Fin m ↦ ε.sign (C.oddEdge k).1 = -1).card : ℤ) -
      ((Finset.univ.filter fun k : Fin m ↦ ε.sign (C.evenEdge k).1 = -1).card : ℤ) :=
  relativeWinding_sec22CycleVectorField ε C.pos
    (fun k ↦ (C.oddEdge k).1) (fun k ↦ (C.evenEdge k).1)

theorem BlowupAlternatingCycle.loopSpinSign_relativeWinding {Γ : BipartiteRibbonGraph.{u}}
    {R : DimerCover Γ} {N m : ℕ} (C : BlowupAlternatingCycle Γ R N m)
    (ε : KasteleynSigning Γ) :
    PoincareHopf.loopSpinSign (C.relativeWinding ε) = (-1 : ℤ) ^ (m + 1) *
      ∏ k : Fin m, (ε.sign (C.evenEdge k).1 : ℤ) * (ε.sign (C.oddEdge k).1 : ℤ) :=
  loopSpinSign_relativeWinding_sec22 ε C.pos
    (fun k ↦ (C.oddEdge k).1) (fun k ↦ (C.evenEdge k).1)

/-- Every face orbit `faceOrbitEdges Γ f` contains at least one edge. -/
theorem one_le_card_faceOrbitEdges {Γ : BipartiteRibbonGraph.{u}} (f : Γ.Face) :
    1 ≤ (faceOrbitEdges Γ f).card := by
  obtain ⟨e, rfl⟩ := Quotient.exists_rep f
  exact Finset.card_pos.mpr ⟨e, (mem_faceOrbitEdges_iff Γ (Quotient.mk'' e) e).mpr rfl⟩

private lemma units_int_cast_mul_cw (u v : ℤˣ) : ((u * v : ℤˣ) : ℤ) = (u : ℤ) * (v : ℤ) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> decide

private lemma units_int_cast_prod_cw {ι : Type*} (s : Finset ι) (f : ι → ℤˣ) :
    ((∏ i ∈ s, f i : ℤˣ) : ℤ) = ∏ i ∈ s, (f i : ℤ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, units_int_cast_mul_cw, ih]

private lemma even_one_add_of_loopSpinSign_eq_one {w : ℤ}
    (h : PoincareHopf.loopSpinSign w = 1) : Even (1 + w) := by
  rw [PoincareHopf.loopSpinSign_def] at h
  have hev : Even (1 + w.natAbs) := by
    rcases Nat.even_or_odd (1 + w.natAbs) with hev | hod
    · exact hev
    · rw [hod.neg_one_pow] at h; exact absurd h (by decide)
  cases w with
  | ofNat n =>
    change Even (1 + n) at hev
    obtain ⟨k, hk⟩ := hev
    exact ⟨(k : ℤ), by change (1 : ℤ) + (n : ℤ) = (k : ℤ) + (k : ℤ); omega⟩
  | negSucc n =>
    change Even (1 + (n + 1)) at hev
    obtain ⟨k, hk⟩ := hev
    rw [Int.negSucc_eq]
    exact ⟨(k : ℤ) - ((n + 1 : ℕ) : ℤ), by omega⟩

/-- **Section II.B Face Even-Singularity-Index Theorem (`main.tex:393–402`)** for an arbitrary
enumeration `fIdx : Fin (faceOrbitEdges Γ f).card ≃ faceOrbitEdges Γ f`. -/
theorem face_even_singularity_index_of_kasteleyn_of_equiv {Γ : BipartiteRibbonGraph.{u}}
    (ε : KasteleynSigning Γ) (f : Γ.Face)
    (fIdx : Fin (faceOrbitEdges Γ f).card ≃ faceOrbitEdges Γ f) :
    let hm : 1 ≤ (faceOrbitEdges Γ f).card := one_le_card_faceOrbitEdges f
    let eOdd : Fin (faceOrbitEdges Γ f).card → Γ.E := fun k ↦ (fIdx k).1
    let eEven : Fin (faceOrbitEdges Γ f).card → Γ.E := fun k ↦ Γ.rotW⁻¹ (fIdx k).1
    Even (1 + PoincareHopf.relativeWinding cycleTangent
      (sec22CycleVectorField ε hm eOdd eEven) cycleTangent_ne_zero
      (sec22CycleVectorField_ne_zero ε hm eOdd eEven)) := by
  intro hm eOdd eEven
  apply even_one_add_of_loopSpinSign_eq_one
  rw [loopSpinSign_relativeWinding_sec22, Finset.prod_mul_distrib]
  have hodd : (∏ k : Fin (faceOrbitEdges Γ f).card, (ε.sign (eOdd k) : ℤ)) =
      ((∏ e ∈ faceOrbitEdges Γ f, ε.sign e : ℤˣ) : ℤ) := by
    rw [← units_int_cast_prod_cw]
    congr 1
    exact (fIdx.prod_comp (fun x : faceOrbitEdges Γ f ↦ ε.sign x.1)).trans
      (Finset.prod_coe_sort (faceOrbitEdges Γ f) ε.sign)
  have heven : (∏ k : Fin (faceOrbitEdges Γ f).card, (ε.sign (eEven k) : ℤ)) =
      ((∏ e ∈ faceOrbitEdges Γ f, ε.sign (Γ.rotW⁻¹ e) : ℤˣ) : ℤ) := by
    rw [← units_int_cast_prod_cw]
    congr 1
    exact (fIdx.prod_comp (fun x : faceOrbitEdges Γ f ↦ ε.sign (Γ.rotW⁻¹ x.1))).trans
      (Finset.prod_coe_sort (faceOrbitEdges Γ f) (fun e ↦ ε.sign (Γ.rotW⁻¹ e)))
  have hprod : (∏ e ∈ faceOrbitEdges Γ f, ε.sign (Γ.rotW⁻¹ e)) *
      (∏ e ∈ faceOrbitEdges Γ f, ε.sign e) = if faceDegree Γ f % 4 = 2 then 1 else -1 :=
    (mul_comm _ _).trans (ε.face_cond f)
  rw [heven, hodd, ← units_int_cast_mul_cw, hprod]
  have hdeg : faceDegree Γ f = 2 * (faceOrbitEdges Γ f).card := faceDegree_def Γ f
  rcases Nat.even_or_odd (faceOrbitEdges Γ f).card with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hmod : faceDegree Γ f % 4 = 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), hq, show q + q + 1 = 2 * q + 1 by omega]
    simp [pow_add, pow_mul]
  · have hmod : faceDegree Γ f % 4 = 2 := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h), hq,
      show 2 * q + 1 + 1 = 2 * (q + 1) by omega]
    simp [pow_mul]

/-- **Section II.B Face Even-Singularity-Index Theorem (`main.tex:393–402`)**: for any Kasteleyn
signing `ε` on `Γ` and any face `f : Γ.Face`, `1 + relativeWinding` around `∂f` is even. -/
theorem face_even_singularity_index_of_kasteleyn {Γ : BipartiteRibbonGraph.{u}}
    (ε : KasteleynSigning Γ) (f : Γ.Face) :
    let hm : 1 ≤ (faceOrbitEdges Γ f).card := one_le_card_faceOrbitEdges f
    let fIdx : Fin (faceOrbitEdges Γ f).card ≃ faceOrbitEdges Γ f :=
      (faceOrbitEdges Γ f).equivFin.symm
    let eOdd : Fin (faceOrbitEdges Γ f).card → Γ.E := fun k ↦ (fIdx k).1
    let eEven : Fin (faceOrbitEdges Γ f).card → Γ.E := fun k ↦ Γ.rotW⁻¹ (fIdx k).1
    Even (1 + PoincareHopf.relativeWinding cycleTangent
      (sec22CycleVectorField ε hm eOdd eEven) cycleTangent_ne_zero
      (sec22CycleVectorField_ne_zero ε hm eOdd eEven)) :=
  face_even_singularity_index_of_kasteleyn_of_equiv ε f (faceOrbitEdges Γ f).equivFin.symm

end AlternatingCycleWrappers

end Papers.arxiv_2408_12066
end
