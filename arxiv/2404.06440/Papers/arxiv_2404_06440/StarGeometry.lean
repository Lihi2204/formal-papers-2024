module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, "Degree of 1-dimensional
   tropical prevariety", arXiv:2404.06440, https://arxiv.org/abs/2404.06440. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.06440/README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.GCD
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Real
public import Papers.arxiv_2404_06440.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Star Prevarieties, Box Upper Bound, and Peeling Polygon Geometry

Formalizes Definition 4.1, equation `(11)` (`\label{52}`), the higher-dimensional star upper bound
remark, and Lemma 4.3 (dynamic edge length bound and boundary-interval classification) of Dima
Grigoriev, "Degree of 1-dimensional tropical prevariety", `arXiv:2404.06440`.

## Main declarations

* `starRay`, `starPrevariety`, `starBound`: rays, star prevarieties in `ℝ^n`, and the box-degree
  formula `B`.
* `tropHilbertBox_starPrevariety_le`: general `ℝ^n` upper bound `TH_V^{(□)}(k) ≤ k * B + 1`.
* `starPolyhedron`, `starConst`, `edgeSeg`, `IsDynamicEdge`, `edgeLen`,
  `sum_edgeLen_lt_starConst`, `starPolyhedron_cases`: 2D peeling polygon, repaired
  Euclidean-length bound `C_star`, and boundary-interval structure.

## Source correspondence

References to `min-plus_Hilbert-2.tex`:
* Def 4.1 (`\label{star}`, lines 1136–1140): `starRay`, `starPrevariety`.
* Equations `(10)`, `(11)` (`\label{50}`, `\label{52}`, lines 1144–1169) & Remark
  (lines 1271–1276): `starBound`, `tropHilbertBox_starPrevariety_le`.
* Lemma 4.3 (`\label{edges}`, lines 1185–1200): `sum_edgeLen_lt_starConst`, `starPolyhedron_cases`.

-/

@[expose] public section

namespace Papers.arxiv_2404_06440

open scoped BigOperators Topology

/-! ### Stars in `ℝ^n` and the general upper bound -/

/-- The closed ray in `ℝ^n` starting at apex `a` with integer direction vector `dir`. -/
def starRay {n : ℕ} (a : Fin n → ℝ) (dir : Fin n → ℤ) : Set (Fin n → ℝ) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ x = fun j ↦ a j + t * (dir j : ℝ)}

/-- Definitional unfolding of `starRay`. -/
theorem starRay_def {n : ℕ} (a : Fin n → ℝ) (dir : Fin n → ℤ) :
    starRay a dir = {x | ∃ t : ℝ, 0 ≤ t ∧ x = fun j ↦ a j + t * (dir j : ℝ)} := rfl

/-- Membership characterization for `starRay`. -/
@[simp] theorem mem_starRay {n : ℕ} {a x : Fin n → ℝ} {dir : Fin n → ℤ} :
    x ∈ starRay a dir ↔ ∃ t : ℝ, 0 ≤ t ∧ x = fun j ↦ a j + t * (dir j : ℝ) := Iff.rfl

/-- A star prevariety in `ℝ^n`: the union of rays with common apex `a` and directions `dirs`. -/
def starPrevariety {n m : ℕ} (a : Fin n → ℝ) (dirs : Fin m → Fin n → ℤ) : Set (Fin n → ℝ) :=
  ⋃ l, starRay a (dirs l)

/-- Definitional unfolding of `starPrevariety`. -/
theorem starPrevariety_def {n m : ℕ} (a : Fin n → ℝ) (dirs : Fin m → Fin n → ℤ) :
    starPrevariety a dirs = ⋃ l, starRay a (dirs l) := rfl

/-- Membership characterization for `starPrevariety`. -/
@[simp] theorem mem_starPrevariety {n m : ℕ} {a x : Fin n → ℝ} {dirs : Fin m → Fin n → ℤ} :
    x ∈ starPrevariety a dirs ↔ ∃ l : Fin m, x ∈ starRay a (dirs l) := Set.mem_iUnion

/-- Translating a star prevariety at the origin by `a` gives the star prevariety at apex `a`. -/
theorem starPrevariety_eq_translate {n m : ℕ} (a : Fin n → ℝ) (dirs : Fin m → Fin n → ℤ) :
    starPrevariety a dirs = (fun x ↦ x + a) '' starPrevariety 0 dirs := by
  ext x; simp only [mem_starPrevariety, mem_starRay, Set.mem_image]
  constructor
  · rintro ⟨l, t, ht, rfl⟩
    refine ⟨fun j ↦ (0 : Fin n → ℝ) j + t * (dirs l j : ℝ), ⟨l, t, ht, rfl⟩, ?_⟩
    ext j; simp [add_comm]
  · rintro ⟨_, ⟨l, t, ht, rfl⟩, rfl⟩
    refine ⟨l, t, ht, ?_⟩
    ext j; simp [add_comm]

/-- Coordinatewise reflection of a star prevariety at the origin reflects its direction vectors. -/
theorem coordReflect_image_starPrevariety {n m : ℕ} (flip : Fin n → Bool)
    (dirs : Fin m → Fin n → ℤ) :
    coordReflect flip '' starPrevariety 0 dirs =
      starPrevariety 0 (fun l j ↦ if flip j then -dirs l j else dirs l j) := by
  ext x; simp only [Set.mem_image, mem_starPrevariety, mem_starRay]
  constructor
  · rintro ⟨_, ⟨l, t, ht, rfl⟩, rfl⟩
    refine ⟨l, t, ht, ?_⟩
    ext j; cases h : flip j <;> simp [coordReflect_apply, h]
  · rintro ⟨l, t, ht, rfl⟩
    refine ⟨fun j ↦ (0 : Fin n → ℝ) j + t * (dirs l j : ℝ), ⟨l, t, ht, rfl⟩, ?_⟩
    ext j; cases h : flip j <;> simp [coordReflect_apply, h]

/-- The tropical box-degree bound `B` associated to a family of ray directions `dirs`. -/
def starBound {n m : ℕ} (dirs : Fin m → Fin n → ℤ) : ℕ :=
  ∑ i : Fin n,
    max (∑ l with 0 < dirs l i, (dirs l i).natAbs)
      (∑ l with dirs l i < 0, (dirs l i).natAbs)

/-- Definitional unfolding of `starBound`. -/
theorem starBound_def {n m : ℕ} (dirs : Fin m → Fin n → ℤ) :
    starBound dirs = ∑ i : Fin n,
      max (∑ l with 0 < dirs l i, (dirs l i).natAbs)
        (∑ l with dirs l i < 0, (dirs l i).natAbs) := rfl

/-- `starBound` is invariant under flipping signs of any subset of coordinates. -/
@[simp] theorem starBound_coordReflect {n m : ℕ} (flip : Fin n → Bool)
    (dirs : Fin m → Fin n → ℤ) :
    starBound (fun l j ↦ if flip j then -dirs l j else dirs l j) = starBound dirs := by
  simp only [starBound_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases h : flip i
  · simp
  · simp only [↓reduceIte, Int.neg_pos, neg_lt_zero, Int.natAbs_neg]
    exact max_comm _ _

private lemma sum_natAbs_of_pos {m : ℕ} (f : Fin m → ℤ) :
    ((∑ l with 0 < f l, (f l).natAbs : ℕ) : ℤ) = ∑ l with 0 < f l, f l := by
  push_cast
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hpos : 0 < f l := (Finset.mem_filter.mp hl).2
  exact abs_of_pos hpos

private lemma sum_natAbs_of_neg {m : ℕ} (f : Fin m → ℤ) :
    ((∑ l with f l < 0, (f l).natAbs : ℕ) : ℤ) = - ∑ l with f l < 0, f l := by
  push_cast; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hneg : f l < 0 := (Finset.mem_filter.mp hl).2
  exact abs_of_neg hneg

/-- General `ℝ^n` upper bound on the box tropical Hilbert function of a star prevariety. -/
theorem tropHilbertBox_starPrevariety_le {n m : ℕ} (a : Fin n → ℝ)
    (dirs : Fin m → Fin n → ℤ) (k : ℕ) :
    tropHilbertBox (starPrevariety a dirs) k ≤ k * starBound dirs + 1 := by
  classical
  rw [starPrevariety_eq_translate, tropHilbertBox_translate]
  obtain ⟨S, hSbox, hind, hcard⟩ :=
    exists_finset_indep_card_eq_tropHilbertBox (starPrevariety 0 dirs) k
  rw [← hcard]
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  obtain ⟨b, v, hv, _, hcert⟩ := hind
  obtain ⟨α₀, hα₀mem, hmin⟩ :=
    Finset.exists_min_image S (fun α ↦ if h : α ∈ S then b ⟨α, h⟩ else 0) hSne
  have hb_min : ∀ α (hα : α ∈ S), b ⟨α₀, hα₀mem⟩ ≤ b ⟨α, hα⟩ := fun α hα ↦ by
    simpa [hα₀mem, hα] using hmin α hα
  let S' := S.erase α₀
  rw [← Finset.card_erase_add_one hα₀mem]; gcongr
  let rayOf : S' → Fin m := fun s ↦
    Classical.choose (mem_starPrevariety.mp (hv ⟨s.1, Finset.erase_subset _ _ s.2⟩))
  let tOf : S' → ℝ := fun s ↦ Classical.choose (mem_starRay.mp (Classical.choose_spec
    (mem_starPrevariety.mp (hv ⟨s.1, Finset.erase_subset _ _ s.2⟩))))
  have hv_eq : ∀ s : S', 0 ≤ tOf s ∧
      v ⟨s.1, Finset.erase_subset _ _ s.2⟩ = fun j ↦ tOf s * (dirs (rayOf s) j : ℝ) := fun s ↦ by
    simpa [tOf, rayOf] using Classical.choose_spec (mem_starRay.mp (Classical.choose_spec
      (mem_starPrevariety.mp (hv ⟨s.1, Finset.erase_subset _ _ s.2⟩))))
  have ht_pos : ∀ s : S', 0 < tOf s := fun s ↦ by
    rcases eq_or_lt_of_le (hv_eq s).1 with ht0 | htpos
    · exfalso
      have hne : (⟨α₀, hα₀mem⟩ : S) ≠ ⟨s.1, Finset.erase_subset _ _ s.2⟩ := fun h ↦
        Finset.notMem_erase α₀ S ((congrArg (· ∈ S') (congrArg Subtype.val h).symm).mp s.2)
      have hlt := hcert ⟨s.1, Finset.erase_subset _ _ s.2⟩ ⟨α₀, hα₀mem⟩ hne
      simp only [tropEval_tropMonomial, ← WithTop.coe_add, WithTop.coe_lt_coe] at hlt
      have hv0 : v ⟨s.1, Finset.erase_subset _ _ s.2⟩ = 0 := by
        rw [(hv_eq s).2, ← ht0]; ext j; simp
      simp only [hv0, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hlt
      linarith [hb_min s.1 (Finset.erase_subset _ _ s.2)]
    · exact htpos
  let dot : (Fin n → ℕ) → Fin m → ℤ := fun α l ↦ ∑ i : Fin n, (α i : ℤ) * dirs l i
  have hsum_v : ∀ (s : S') (α : Fin n → ℕ),
      ∑ j : Fin n, (α j : ℝ) * v ⟨s.1, Finset.erase_subset _ _ s.2⟩ j =
        tOf s * (dot α (rayOf s) : ℝ) := fun s α ↦ by
    simp only [dot, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [(hv_eq s).2]; ring
  have hlt_dot : ∀ s : S', dot s.1 (rayOf s) < dot α₀ (rayOf s) := fun s ↦ by
    have hne : (⟨α₀, hα₀mem⟩ : S) ≠ ⟨s.1, Finset.erase_subset _ _ s.2⟩ := fun h ↦
      Finset.notMem_erase α₀ S ((congrArg (· ∈ S') (congrArg Subtype.val h).symm).mp s.2)
    have hlt := hcert ⟨s.1, Finset.erase_subset _ _ s.2⟩ ⟨α₀, hα₀mem⟩ hne
    simp only [tropEval_tropMonomial, ← WithTop.coe_add, WithTop.coe_lt_coe] at hlt
    rw [hsum_v s s.1, hsum_v s α₀] at hlt
    have hb0 := hb_min s.1 (Finset.erase_subset _ _ s.2)
    exact_mod_cast (by nlinarith [ht_pos s] : (dot s.1 (rayOf s) : ℝ) < (dot α₀ (rayOf s) : ℝ))
  have hinj_pair : Function.Injective (fun s : S' ↦ (rayOf s, dot s.1 (rayOf s))) := by
    intro s₁ s₂ heq
    have hray : rayOf s₁ = rayOf s₂ := congrArg Prod.fst heq
    have hdot : dot s₁.1 (rayOf s₁) = dot s₂.1 (rayOf s₁) := by
      simpa [hray] using congrArg Prod.snd heq
    by_contra hne
    have hneS : (⟨s₁.1, Finset.erase_subset _ _ s₁.2⟩ : S) ≠
        ⟨s₂.1, Finset.erase_subset _ _ s₂.2⟩ :=
      fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : S → Fin n → ℕ) h))
    have h1 := hcert _ _ hneS.symm; have h2 := hcert _ _ hneS
    simp only [tropEval_tropMonomial, ← WithTop.coe_add, WithTop.coe_lt_coe] at h1 h2
    rw [hsum_v s₁ s₁.1, hsum_v s₁ s₂.1, hdot] at h1
    rw [hsum_v s₂ s₂.1, hsum_v s₂ s₁.1, ← hray, hdot] at h2
    linarith
  let lo : Fin m → ℤ := fun l ↦ ∑ i : Fin n, if dirs l i < 0 then (k : ℤ) * dirs l i else 0
  let hi : Fin m → ℤ := fun l ↦ dot α₀ l
  let target : Finset (Fin m × ℤ) :=
    Finset.univ.biUnion fun l ↦ (Finset.Ico (lo l) (hi l)).image (l, ·)
  have hlo_bound : ∀ α ∈ S, ∀ l : Fin m, lo l ≤ dot α l := fun α hα l ↦
    Finset.sum_le_sum fun i _ ↦ by
      have hle_k : (α i : ℤ) ≤ k := by exact_mod_cast mem_monomialBoxDecls.mp (hSbox hα) i
      split_ifs with hneg
      · nlinarith
      · exact mul_nonneg (Nat.cast_nonneg _) (not_lt.mp hneg)
  have hcard_le : S'.card ≤ ∑ l : Fin m, (Finset.Ico (lo l) (hi l)).card := by
    have himg : Finset.univ.image (fun s : S' ↦ (rayOf s, dot s.1 (rayOf s))) ⊆ target := by
      intro x hx; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
      simp only [target, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_Ico]
      exact ⟨rayOf s, dot s.1 (rayOf s),
        ⟨hlo_bound s.1 (Finset.erase_subset _ _ s.2) _, hlt_dot s⟩, rfl⟩
    calc S'.card = Fintype.card S' := (Fintype.card_coe S').symm
      _ = (Finset.univ.image (fun s : S' ↦ (rayOf s, dot s.1 (rayOf s)))).card :=
        (Finset.card_image_of_injective Finset.univ hinj_pair).symm
      _ ≤ target.card := Finset.card_le_card himg
      _ ≤ ∑ l : Fin m, ((Finset.Ico (lo l) (hi l)).image (l, ·)).card := Finset.card_biUnion_le
      _ ≤ ∑ l : Fin m, (Finset.Ico (lo l) (hi l)).card :=
        Finset.sum_le_sum fun l _ ↦ Finset.card_image_le
  refine hcard_le.trans ?_
  simp_rw [Int.card_Ico]; zify
  rw [Finset.sum_congr rfl fun l _ ↦ Int.toNat_of_nonneg (sub_nonneg.mpr (hlo_bound α₀ hα₀mem l))]
  have hswap : ∑ l : Fin m, (hi l - lo l) =
      ∑ i : Fin n, ((α₀ i : ℤ) * ((∑ l with 0 < dirs l i, (dirs l i).natAbs : ℕ) : ℤ) +
        ((k - α₀ i : ℕ) : ℤ) * ((∑ l with dirs l i < 0, (dirs l i).natAbs : ℕ) : ℤ)) := by
    simp only [hi, lo, dot, ← Finset.sum_sub_distrib]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hα₀_le : α₀ i ≤ k := mem_monomialBoxDecls.mp (hSbox hα₀mem) i
    rw [sum_natAbs_of_pos, sum_natAbs_of_neg]
    have hsplit : ∀ l : Fin m, (α₀ i : ℤ) * dirs l i -
        (if dirs l i < 0 then (k : ℤ) * dirs l i else 0) =
        (if 0 < dirs l i then (α₀ i : ℤ) * dirs l i else 0) +
        (if dirs l i < 0 then ((k - α₀ i : ℕ) : ℤ) * (-dirs l i) else 0) := fun l ↦ by
      have hcast : ((k - α₀ i : ℕ) : ℤ) = (k : ℤ) - α₀ i := by exact_mod_cast Int.ofNat_sub hα₀_le
      rcases lt_trichotomy (dirs l i) 0 with hlt | heq | hgt
      · simp [hlt, not_lt.mpr hlt.le, hcast]; ring
      · simp [heq]
      · simp [hgt, not_lt.mpr hgt.le]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter]
    rw [Finset.mul_sum, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hswap, starBound_def]; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hα₀_le : α₀ i ≤ k := mem_monomialBoxDecls.mp (hSbox hα₀mem) i
  let M : ℤ := max (∑ l with 0 < dirs l i, |dirs l i|) (∑ l with dirs l i < 0, |dirs l i|)
  have hcast : ((k - α₀ i : ℕ) : ℤ) = (k : ℤ) - α₀ i := by exact_mod_cast Int.ofNat_sub hα₀_le
  calc (α₀ i : ℤ) * ∑ l with 0 < dirs l i, |dirs l i| +
        ((k - α₀ i : ℕ) : ℤ) * ∑ l with dirs l i < 0, |dirs l i|
      ≤ (α₀ i : ℤ) * M + ((k - α₀ i : ℕ) : ℤ) * M := by
        gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
    _ = (k : ℤ) * M := by rw [hcast]; ring

/-! ### 2D star peeling polygon and Euclidean length bound -/

/-- The constant `C_star` for a 2D ray family `dirs`: `⌈∑ l, √(u_l^2 + v_l^2)⌉ + 1`. -/
noncomputable def starConst {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) : ℕ :=
  Nat.ceil (∑ l : Fin r, Real.sqrt ((dirs l 0 : ℝ) ^ 2 + (dirs l 1 : ℝ) ^ 2)) + 1

/-- Definitional unfolding of `starConst`. -/
theorem starConst_def {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) :
    starConst dirs =
      Nat.ceil (∑ l : Fin r, Real.sqrt ((dirs l 0 : ℝ) ^ 2 + (dirs l 1 : ℝ) ^ 2)) + 1 := rfl

/-- `starConst dirs` is always strictly positive (`≥ 1`). -/
theorem starConst_pos {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) : 0 < starConst dirs :=
  Nat.succ_pos _

/-- The sum of ray-vector Euclidean norms is strictly less than `(starConst dirs : ℝ)`. -/
theorem sum_sqrt_lt_starConst {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) :
    ∑ l : Fin r, Real.sqrt ((dirs l 0 : ℝ) ^ 2 + (dirs l 1 : ℝ) ^ 2) < (starConst dirs : ℝ) := by
  have hceil : ∑ l : Fin r, Real.sqrt ((dirs l 0 : ℝ) ^ 2 + (dirs l 1 : ℝ) ^ 2) ≤
      (Nat.ceil (∑ l : Fin r, Real.sqrt ((dirs l 0 : ℝ) ^ 2 + (dirs l 1 : ℝ) ^ 2)) : ℝ) :=
    Nat.le_ceil _
  rw [starConst_def]; push_cast; linarith

/-- The 2D peeling polygon `P_k(c) = [0, k]^2 ∩ ⋂_l {u_l x + v_l y ≥ c_l}`. -/
def starPolyhedron {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ) (c : Fin r → ℤ) :
    Set (Fin 2 → ℝ) :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ (k : ℝ) ∧ 0 ≤ p 1 ∧ p 1 ≤ (k : ℝ) ∧
    ∀ l : Fin r, (c l : ℝ) ≤ (dirs l 0 : ℝ) * p 0 + (dirs l 1 : ℝ) * p 1}

/-- Definitional unfolding of `starPolyhedron`. -/
theorem starPolyhedron_def {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ) (c : Fin r → ℤ) :
    starPolyhedron dirs k c = {p | 0 ≤ p 0 ∧ p 0 ≤ (k : ℝ) ∧ 0 ≤ p 1 ∧ p 1 ≤ (k : ℝ) ∧
      ∀ l : Fin r, (c l : ℝ) ≤ (dirs l 0 : ℝ) * p 0 + (dirs l 1 : ℝ) * p 1} := rfl

/-- Membership characterization for `starPolyhedron`. -/
@[simp] theorem mem_starPolyhedron {r : ℕ} {dirs : Fin r → Fin 2 → ℤ} {k : ℕ}
    {c : Fin r → ℤ} {p : Fin 2 → ℝ} :
    p ∈ starPolyhedron dirs k c ↔
      0 ≤ p 0 ∧ p 0 ≤ (k : ℝ) ∧ 0 ≤ p 1 ∧ p 1 ≤ (k : ℝ) ∧
      ∀ l : Fin r, (c l : ℝ) ≤ (dirs l 0 : ℝ) * p 0 + (dirs l 1 : ℝ) * p 1 := Iff.rfl

/-- Monotonicity of `starPolyhedron` under decreasing `c`. -/
theorem starPolyhedron_mono {r : ℕ} {dirs : Fin r → Fin 2 → ℤ} {k : ℕ} {c₁ c₂ : Fin r → ℤ}
    (hc : ∀ l, c₂ l ≤ c₁ l) : starPolyhedron dirs k c₁ ⊆ starPolyhedron dirs k c₂ :=
  fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun l ↦
    le_trans (by exact_mod_cast hc l) (hp.2.2.2.2 l)⟩

/-- The boundary segment of `starPolyhedron dirs k c` along `{u_l x + v_l y = c_l}`. -/
def edgeSeg {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ) (c : Fin r → ℤ) (l : Fin r) :
    Set (Fin 2 → ℝ) :=
  {p ∈ starPolyhedron dirs k c | (dirs l 0 : ℝ) * p 0 + (dirs l 1 : ℝ) * p 1 = (c l : ℝ)}

/-- Definitional unfolding of `edgeSeg`. -/
theorem edgeSeg_def {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ) (c : Fin r → ℤ) (l : Fin r) :
    edgeSeg dirs k c l =
      {p ∈ starPolyhedron dirs k c | (dirs l 0 : ℝ) * p 0 + (dirs l 1 : ℝ) * p 1 = (c l : ℝ)} :=
  rfl

/-- Membership characterization for `edgeSeg`. -/
@[simp] theorem mem_edgeSeg {r : ℕ} {dirs : Fin r → Fin 2 → ℤ} {k : ℕ} {c : Fin r → ℤ}
    {l : Fin r} {p : Fin 2 → ℝ} :
    p ∈ edgeSeg dirs k c l ↔
      p ∈ starPolyhedron dirs k c ∧ (dirs l 0 : ℝ) * p 0 + (dirs l 1 : ℝ) * p 1 = (c l : ℝ) :=
  Iff.rfl

/-- A set `S ⊆ ℝ^2` contains an inner integer lattice point `w : Fin 2 → ℕ` when `w` is a
strict convex combination of two distinct points `p ≠ q` in `S`. -/
def HasInnerIntPoint (S : Set (Fin 2 → ℝ)) : Prop :=
  ∃ (p q : Fin 2 → ℝ) (θ : ℝ) (w : Fin 2 → ℕ),
    p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ 0 < θ ∧ θ < 1 ∧
      (fun j ↦ (w j : ℝ)) = fun j ↦ (1 - θ) * p j + θ * q j

/-- Definitional unfolding of `HasInnerIntPoint`. -/
theorem hasInnerIntPoint_def (S : Set (Fin 2 → ℝ)) :
    HasInnerIntPoint S ↔ ∃ (p q : Fin 2 → ℝ) (θ : ℝ) (w : Fin 2 → ℕ),
      p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ 0 < θ ∧ θ < 1 ∧
        (fun j ↦ (w j : ℝ)) = fun j ↦ (1 - θ) * p j + θ * q j := Iff.rfl

/-- The segment `edgeSeg dirs k c l` is a *dynamic edge* of `P_k(c)` if it has at least two
distinct points and intersects the open square `(0, k)^2`. -/
def IsDynamicEdge {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ) (c : Fin r → ℤ) (l : Fin r) :
    Prop :=
  ∃ p q : Fin 2 → ℝ, p ∈ edgeSeg dirs k c l ∧ q ∈ edgeSeg dirs k c l ∧ p ≠ q ∧
    ∃ r_pt ∈ edgeSeg dirs k c l, 0 < r_pt 0 ∧ r_pt 0 < (k : ℝ) ∧ 0 < r_pt 1 ∧ r_pt 1 < (k : ℝ)

/-- Definitional unfolding of `IsDynamicEdge`. -/
theorem isDynamicEdge_def {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ) (c : Fin r → ℤ)
    (l : Fin r) :
    IsDynamicEdge dirs k c l ↔
      ∃ p q : Fin 2 → ℝ, p ∈ edgeSeg dirs k c l ∧ q ∈ edgeSeg dirs k c l ∧ p ≠ q ∧
        ∃ r_pt ∈ edgeSeg dirs k c l,
          0 < r_pt 0 ∧ r_pt 0 < (k : ℝ) ∧ 0 < r_pt 1 ∧ r_pt 1 < (k : ℝ) :=
  Iff.rfl

/-- Euclidean distance in `ℝ^2` between two points `p, q : Fin 2 → ℝ`. -/
noncomputable def euclidDist2 (p q : Fin 2 → ℝ) : ℝ :=
  Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)

/-- Definitional unfolding of `euclidDist2`. -/
theorem euclidDist2_def (p q : Fin 2 → ℝ) :
    euclidDist2 p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := rfl

private lemma abs_sub_le_euclidDist2_zero (p q : Fin 2 → ℝ) :
    |p 0 - q 0| ≤ euclidDist2 p q := by
  rw [euclidDist2_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private lemma abs_sub_le_euclidDist2_one (p q : Fin 2 → ℝ) :
    |p 1 - q 1| ≤ euclidDist2 p q := by
  rw [euclidDist2_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- The Euclidean length of the dynamic edge `l` of `P_k(c)` (zero if `l` is not dynamic). -/
noncomputable def edgeLen {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ) (c : Fin r → ℤ)
    (l : Fin r) : ℝ :=
  sSup ({0} ∪ {d : ℝ | IsDynamicEdge dirs k c l ∧
    ∃ p ∈ edgeSeg dirs k c l, ∃ q ∈ edgeSeg dirs k c l, d = euclidDist2 p q})

/-- Definitional unfolding of `edgeLen`. -/
theorem edgeLen_def {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ) (c : Fin r → ℤ) (l : Fin r) :
    edgeLen dirs k c l = sSup ({0} ∪ {d : ℝ | IsDynamicEdge dirs k c l ∧
      ∃ p ∈ edgeSeg dirs k c l, ∃ q ∈ edgeSeg dirs k c l, d = euclidDist2 p q}) := rfl

private lemma edgeLen_bddAbove {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ) (c : Fin r → ℤ)
    (l : Fin r) :
    BddAbove ({0} ∪ {d : ℝ | IsDynamicEdge dirs k c l ∧
      ∃ p ∈ edgeSeg dirs k c l, ∃ q ∈ edgeSeg dirs k c l, d = euclidDist2 p q}) := by
  refine ⟨Real.sqrt (2 * (k : ℝ) ^ 2), ?_⟩
  rintro d (rfl | ⟨_, p', hp', q', hq', rfl⟩)
  · exact Real.sqrt_nonneg _
  · have hp0 := hp'.1.1; have hp0k := hp'.1.2.1; have hp1 := hp'.1.2.2.1; have hp1k := hp'.1.2.2.2.1
    have hq0 := hq'.1.1; have hq0k := hq'.1.2.1; have hq1 := hq'.1.2.2.1; have hq1k := hq'.1.2.2.2.1
    have hsq0 : (p' 0 - q' 0) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have h : |p' 0 - q' 0| ≤ (k : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [← sq_abs (p' 0 - q' 0)]; nlinarith [abs_nonneg (p' 0 - q' 0)]
    have hsq1 : (p' 1 - q' 1) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have h : |p' 1 - q' 1| ≤ (k : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [← sq_abs (p' 1 - q' 1)]; nlinarith [abs_nonneg (p' 1 - q' 1)]
    rw [euclidDist2_def]
    exact Real.sqrt_le_sqrt (by linarith)

private lemma edgeLen_nonneg {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ) (c : Fin r → ℤ)
    (l : Fin r) : 0 ≤ edgeLen dirs k c l :=
  le_csSup (edgeLen_bddAbove dirs k c l) (Or.inl rfl)

private lemma euclidDist2_le_edgeLen {r : ℕ} {dirs : Fin r → Fin 2 → ℤ} {k : ℕ}
    {c : Fin r → ℤ} {l : Fin r} (hdyn : IsDynamicEdge dirs k c l) {p q : Fin 2 → ℝ}
    (hp : p ∈ edgeSeg dirs k c l) (hq : q ∈ edgeSeg dirs k c l) :
    euclidDist2 p q ≤ edgeLen dirs k c l :=
  le_csSup (edgeLen_bddAbove dirs k c l) (Or.inr ⟨hdyn, p, hp, q, hq, rfl⟩)

private lemma euclidDist2_le_norm_of_no_inner_int {u v c₀ : ℤ} (hgcd : Int.gcd u v = 1)
    {S : Set (Fin 2 → ℝ)} (hS_box : ∀ p ∈ S, 0 ≤ p 0 ∧ 0 ≤ p 1)
    (hS_line : ∀ p ∈ S, (u : ℝ) * p 0 + (v : ℝ) * p 1 = (c₀ : ℝ))
    (hno : ¬ HasInnerIntPoint S) {p q : Fin 2 → ℝ} (hp : p ∈ S) (hq : q ∈ S) :
    euclidDist2 p q ≤ Real.sqrt ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) := by
  have hbez : (u : ℤ) * u.gcdA v + (v : ℤ) * u.gcdB v = 1 := by
    have h := Int.gcd_eq_gcd_ab u v; rw [hgcd] at h; exact_mod_cast h.symm
  let x₀ : ℤ := c₀ * u.gcdA v
  let y₀ : ℤ := c₀ * u.gcdB v
  have hxy₀ : (u : ℝ) * (x₀ : ℝ) + (v : ℝ) * (y₀ : ℝ) = (c₀ : ℝ) := by
    exact_mod_cast (by calc (u : ℤ) * x₀ + v * y₀ = c₀ * (u * u.gcdA v + v * u.gcdB v) := by ring
      _ = c₀ := by rw [hbez, mul_one])
  have hbezR : (u : ℝ) * (u.gcdA v : ℝ) + (v : ℝ) * (u.gcdB v : ℝ) = 1 := by exact_mod_cast hbez
  let param : (Fin 2 → ℝ) → ℝ := fun r ↦ (u.gcdB v : ℝ) * (r 0 - x₀) - (u.gcdA v : ℝ) * (r 1 - y₀)
  have hparam : ∀ r ∈ S, r 0 = (x₀ : ℝ) + (v : ℝ) * param r ∧
      r 1 = (y₀ : ℝ) - (u : ℝ) * param r := fun r hr ↦ by
    have hl : (u : ℝ) * (r 0 - x₀) + (v : ℝ) * (r 1 - y₀) = 0 := by linarith [hS_line r hr]
    constructor <;> dsimp only [param]
    · linear_combination -(r 0 - x₀) * hbezR + (u.gcdA v : ℝ) * hl
    · linear_combination -(r 1 - y₀) * hbezR + (u.gcdB v : ℝ) * hl
  have hdist : euclidDist2 p q = |param p - param q| * Real.sqrt ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) := by
    obtain ⟨hp0, hp1⟩ := hparam p hp; obtain ⟨hq0, hq1⟩ := hparam q hq
    rw [euclidDist2_def, hp0, hp1, hq0, hq1]
    have hsq : ((x₀ : ℝ) + (v : ℝ) * param p - ((x₀ : ℝ) + (v : ℝ) * param q)) ^ 2 +
        ((y₀ : ℝ) - (u : ℝ) * param p - ((y₀ : ℝ) - (u : ℝ) * param q)) ^ 2 =
        (param p - param q) ^ 2 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) := by ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have habs_le : |param p - param q| ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hstep : ∀ a b : Fin 2 → ℝ, a ∈ S → b ∈ S → param a + 1 < param b → False :=
      fun a b ha hb hlt ↦ by
      let m : ℤ := Int.floor (param a) + 1
      have hma : param a < (m : ℝ) := by exact_mod_cast Int.lt_floor_add_one (param a)
      have hmb : (m : ℝ) < param b := by have := Int.floor_le (param a); push_cast [m]; linarith
      let θ : ℝ := ((m : ℝ) - param a) / (param b - param a)
      have hden : 0 < param b - param a := by linarith
      have hθ0 : 0 < θ := div_pos (by linarith) hden
      have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
      have hθ_eq : (1 - θ) * param a + θ * param b = (m : ℝ) := by
        dsimp only [θ]; field_simp [hden.ne']; ring
      obtain ⟨ha0, ha1⟩ := hparam a ha; obtain ⟨hb0, hb1⟩ := hparam b hb
      let wx : ℤ := x₀ + v * m
      let wy : ℤ := y₀ - u * m
      have hx_eq : (1 - θ) * a 0 + θ * b 0 = (wx : ℝ) := by
        rw [ha0, hb0]; push_cast [wx]; linear_combination (v : ℝ) * hθ_eq
      have hy_eq : (1 - θ) * a 1 + θ * b 1 = (wy : ℝ) := by
        rw [ha1, hb1]; push_cast [wy]; linear_combination -(u : ℝ) * hθ_eq
      have hwx_nn : 0 ≤ wx := by
        exact_mod_cast (hx_eq ▸ add_nonneg
          (mul_nonneg (by linarith) (hS_box a ha).1) (mul_nonneg hθ0.le (hS_box b hb).1) :
          (0 : ℝ) ≤ (wx : ℝ))
      have hwy_nn : 0 ≤ wy := by
        exact_mod_cast (hy_eq ▸ add_nonneg
          (mul_nonneg (by linarith) (hS_box a ha).2) (mul_nonneg hθ0.le (hS_box b hb).2) :
          (0 : ℝ) ≤ (wy : ℝ))
      refine hno ⟨a, b, θ, ![wx.toNat, wy.toNat], ha, hb,
        fun h ↦ by subst h; linarith, hθ0, hθ1, funext fun j ↦ ?_⟩
      fin_cases j
      · change (wx.toNat : ℝ) = (1 - θ) * a 0 + θ * b 0
        rw [hx_eq]; exact_mod_cast Int.toNat_of_nonneg hwx_nn
      · change (wy.toNat : ℝ) = (1 - θ) * a 1 + θ * b 1
        rw [hy_eq]; exact_mod_cast Int.toNat_of_nonneg hwy_nn
    rcases abs_cases (param p - param q) with ⟨_, _⟩ | ⟨_, _⟩
    · exact hstep q p hq hp (by linarith)
    · exact hstep p q hp hq (by linarith)
  rw [hdist]; exact mul_le_of_le_one_left (Real.sqrt_nonneg _) habs_le

/-- If no dynamic edge of `P_k(c)` contains an inner integer point, the sum of Euclidean lengths of
all dynamic edges is strictly less than `(starConst dirs : ℝ)`. -/
theorem sum_edgeLen_lt_starConst {r : ℕ} {dirs : Fin r → Fin 2 → ℤ}
    (hgcd : ∀ l, Int.gcd (dirs l 0) (dirs l 1) = 1) (k : ℕ) (c : Fin r → ℤ)
    (hno : ∀ l, IsDynamicEdge dirs k c l → ¬ HasInnerIntPoint (edgeSeg dirs k c l)) :
    ∑ l : Fin r, edgeLen dirs k c l < (starConst dirs : ℝ) := by
  have hle : ∀ l : Fin r,
      edgeLen dirs k c l ≤ Real.sqrt ((dirs l 0 : ℝ) ^ 2 + (dirs l 1 : ℝ) ^ 2) := fun l ↦ by
    rw [edgeLen_def]
    refine csSup_le (Set.insert_nonempty _ _) ?_
    rintro d (rfl | ⟨hdyn, a, ha, b, hb, rfl⟩)
    · exact Real.sqrt_nonneg _
    · exact euclidDist2_le_norm_of_no_inner_int (S := edgeSeg dirs k c l) (hgcd l)
        (fun x hx ↦ ⟨hx.1.1, hx.1.2.2.1⟩) (fun x hx ↦ hx.2) (hno l hdyn) ha hb
  exact (Finset.sum_le_sum fun l _ ↦ hle l).trans_lt (sum_sqrt_lt_starConst dirs)

private noncomputable def upperLine {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (c : Fin r → ℤ)
    (l : Fin r) (x : ℝ) : ℝ :=
  ((dirs l 0 : ℝ) * x - (c l : ℝ)) / (-(dirs l 1 : ℝ))

private noncomputable def lowerLine {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (c : Fin r → ℤ)
    (l : Fin r) (x : ℝ) : ℝ :=
  ((c l : ℝ) - (dirs l 0 : ℝ) * x) / (dirs l 1 : ℝ)

private noncomputable def upperEnv {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ) (c : Fin r → ℤ)
    (x : ℝ) : ℝ :=
  let S := Finset.univ.filter fun l ↦ dirs l 1 < 0
  if h : S.Nonempty then min (k : ℝ) (S.inf' h fun l ↦ upperLine dirs c l x) else (k : ℝ)

private noncomputable def lowerEnv {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (c : Fin r → ℤ)
    (x : ℝ) : ℝ :=
  let S := Finset.univ.filter fun l ↦ 0 < dirs l 1
  if h : S.Nonempty then max (0 : ℝ) (S.sup' h fun l ↦ lowerLine dirs c l x) else 0

private lemma continuous_finset_inf' {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → ℝ → ℝ) (hf : ∀ a ∈ S, Continuous (f a)) :
    Continuous (fun x ↦ S.inf' hS fun a ↦ f a x) := by
  classical
  induction S using Finset.induction with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a s _ ih =>
    by_cases hs : s.Nonempty
    · rw [show (fun x ↦ (insert a s).inf' hS fun b ↦ f b x) =
          (fun x ↦ min (f a x) (s.inf' hs fun b ↦ f b x)) by ext x; exact Finset.inf'_insert hs _]
      exact (hf a (Finset.mem_insert_self a s)).min
        (ih hs fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    · have : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst this; simpa using hf a (Finset.mem_insert_self a ∅)

private lemma continuous_finset_sup' {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → ℝ → ℝ) (hf : ∀ a ∈ S, Continuous (f a)) :
    Continuous (fun x ↦ S.sup' hS fun a ↦ f a x) := by
  have hneg : Continuous (fun x ↦ -(S.inf' hS fun a ↦ -f a x)) :=
    (continuous_finset_inf' S hS (fun a x ↦ -f a x) fun a ha ↦ (hf a ha).neg).neg
  refine hneg.congr fun x ↦ ?_
  exact le_antisymm
    (neg_le.mp (Finset.le_inf' hS _ fun _ ha ↦ neg_le_neg (Finset.le_sup' (fun a ↦ f a x) ha)))
    (Finset.sup'_le hS _ fun _ ha ↦ le_neg.mp (Finset.inf'_le (fun a ↦ -f a x) ha))

private lemma continuous_upperEnv {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ) (c : Fin r → ℤ) :
    Continuous (upperEnv dirs k c) := by
  classical
  by_cases h : (Finset.univ.filter fun l ↦ dirs l 1 < 0).Nonempty
  · rw [show upperEnv dirs k c = fun x ↦ min (k : ℝ)
        ((Finset.univ.filter fun l ↦ dirs l 1 < 0).inf' h fun l ↦ upperLine dirs c l x)
      by ext x; dsimp only [upperEnv]; rw [dite_eq_left h]]
    exact continuous_const.min (continuous_finset_inf' _ h _ fun l _ ↦
      ((continuous_const.mul continuous_id').sub continuous_const).div_const _)
  · rw [show upperEnv dirs k c = fun _ ↦ (k : ℝ)
      by ext x; dsimp only [upperEnv]; rw [dite_eq_right h]]
    exact continuous_const

private lemma continuous_lowerEnv {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (c : Fin r → ℤ) :
    Continuous (lowerEnv dirs c) := by
  classical
  by_cases h : (Finset.univ.filter fun l ↦ 0 < dirs l 1).Nonempty
  · rw [show lowerEnv dirs c = fun x ↦ max (0 : ℝ)
        ((Finset.univ.filter fun l ↦ 0 < dirs l 1).sup' h fun l ↦ lowerLine dirs c l x)
      by ext x; dsimp only [lowerEnv]; rw [dite_eq_left h]]
    exact continuous_const.max (continuous_finset_sup' _ h _ fun l _ ↦
      (continuous_const.sub (continuous_const.mul continuous_id')).div_const _)
  · rw [show lowerEnv dirs c = fun _ ↦ (0 : ℝ)
      by ext x; dsimp only [lowerEnv]; rw [dite_eq_right h]]
    exact continuous_const

private lemma upperEnv_le_k {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ) (c : Fin r → ℤ)
    (x : ℝ) : upperEnv dirs k c x ≤ (k : ℝ) := by
  dsimp only [upperEnv]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]

private lemma zero_le_lowerEnv {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (c : Fin r → ℤ)
    (x : ℝ) : 0 ≤ lowerEnv dirs c x := by
  dsimp only [lowerEnv]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]

private lemma mem_starPolyhedron_iff_envelopes {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ)
    (c : Fin r → ℤ) (x y : ℝ) :
    ![x, y] ∈ starPolyhedron dirs k c ↔
      0 ≤ x ∧ x ≤ (k : ℝ) ∧ lowerEnv dirs c x ≤ y ∧ y ≤ upperEnv dirs k c x ∧
      ∀ l : Fin r, dirs l 1 = 0 → (c l : ℝ) ≤ (dirs l 0 : ℝ) * x := by
  rw [mem_starPolyhedron]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨hx0, hxk, hy0, hyk, hdir⟩
    refine ⟨hx0, hxk, ?_, ?_, fun l hl0 ↦ by simpa [hl0] using hdir l⟩
    · dsimp only [lowerEnv]; split_ifs with h
      · refine max_le hy0 (Finset.sup'_le h _ fun l hl ↦ ?_)
        exact (div_le_iff₀ (by exact_mod_cast (Finset.mem_filter.mp hl).2)).mpr
          (by linarith [hdir l])
      · exact hy0
    · dsimp only [upperEnv]; split_ifs with h
      · refine le_min hyk (Finset.le_inf' h _ fun l hl ↦ ?_)
        exact (le_div_iff₀ (by exact_mod_cast Int.neg_pos_of_neg (Finset.mem_filter.mp hl).2)).mpr
          (by linarith [hdir l])
      · exact hyk
  · rintro ⟨hx0, hxk, hL, hU, h0⟩
    refine ⟨hx0, hxk, (zero_le_lowerEnv dirs c x).trans hL,
      hU.trans (upperEnv_le_k dirs k c x), fun l ↦ ?_⟩
    rcases lt_trichotomy (dirs l 1) 0 with hv_neg | hv_zero | hv_pos
    · have hl : l ∈ Finset.univ.filter fun l ↦ dirs l 1 < 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_neg⟩
      have hU' := hU; dsimp only [upperEnv] at hU'; rw [dite_eq_left ⟨l, hl⟩] at hU'
      have hmul := (le_div_iff₀ (by exact_mod_cast Int.neg_pos_of_neg hv_neg)).mp
        (hU'.trans ((min_le_right _ _).trans (Finset.inf'_le _ hl)))
      linarith
    · simpa [hv_zero] using h0 l hv_zero
    · have hl : l ∈ Finset.univ.filter fun l ↦ 0 < dirs l 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_pos⟩
      have hL' := hL; dsimp only [lowerEnv] at hL'; rw [dite_eq_left ⟨l, hl⟩] at hL'
      have hv : (0 : ℝ) < (dirs l 1 : ℝ) := by exact_mod_cast hv_pos
      have hmul := (div_le_iff₀ hv).mp
        (((Finset.le_sup' (fun l ↦ lowerLine dirs c l x) hl).trans (le_max_right _ _)).trans hL')
      linarith

private lemma lowerEnv_zero {r : ℕ} {dirs : Fin r → Fin 2 → ℤ} {c : Fin r → ℤ}
    (hc : ∀ l, c l < 0) : lowerEnv dirs c 0 = 0 := by
  dsimp only [lowerEnv]; split_ifs with h
  · refine max_eq_left (Finset.sup'_le h _ fun l hl ↦ ?_)
    have hv : (0 : ℝ) < (dirs l 1 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hl).2
    have hcl : (c l : ℝ) < 0 := by exact_mod_cast hc l
    dsimp only [lowerLine]; rw [mul_zero, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg hcl.le hv.le
  · rfl

private lemma upperEnv_pos_at_zero {r : ℕ} {dirs : Fin r → Fin 2 → ℤ} {k : ℕ} (hk : 0 < k)
    {c : Fin r → ℤ} (hc : ∀ l, c l < 0) : 0 < upperEnv dirs k c 0 := by
  dsimp only [upperEnv]; split_ifs with h
  · refine lt_min (Nat.cast_pos.mpr hk) ((Finset.lt_inf'_iff h).mpr fun l hl ↦ ?_)
    have hv : (0 : ℝ) < -(dirs l 1 : ℝ) := by
      exact_mod_cast Int.neg_pos_of_neg (Finset.mem_filter.mp hl).2
    have hcl : (c l : ℝ) < 0 := by exact_mod_cast hc l
    dsimp only [upperLine]; rw [mul_zero, zero_sub]; exact div_pos (by linarith) hv
  · exact Nat.cast_pos.mpr hk

private lemma isClosed_interval_and {P : ℝ → Prop} (a b : ℝ) (hP : IsClosed {x : ℝ | P x}) :
    IsClosed {x : ℝ | a ≤ x ∧ x ≤ b ∧ P x} :=
  isClosed_Ici.inter (isClosed_Iic.inter hP)

private lemma interval_cover_variation {r : ℕ} (S : Finset (Fin r))
    (I : Fin r → Set ℝ) (U : ℝ → ℝ) (len : Fin r → ℝ) (hlen_nn : ∀ l, 0 ≤ len l)
    (hclosed : ∀ l ∈ S, IsClosed (I l))
    (hseg : ∀ l ∈ S, ∀ a b, a < b → a ∈ I l → b ∈ I l → b - a ≤ len l ∧ |U b - U a| ≤ len l)
    {α β : ℝ} (hαβ : α ≤ β) (hcov : ∀ x, α ≤ x → x ≤ β → ∃ l ∈ S, x ∈ I l) :
    β - α ≤ ∑ l ∈ S, len l ∧ |U β - U α| ≤ ∑ l ∈ S, len l := by
  induction hn : S.card using Nat.strong_induction_on generalizing S α with
  | ind n ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · simp [Finset.sum_nonneg fun l _ ↦ hlen_nn l]
    obtain ⟨l, hlS, hαI⟩ := hcov α le_rfl hlt.le
    let J : Set ℝ := {x : ℝ | α ≤ x ∧ x ≤ β ∧ x ∈ I l}
    have hJ_bdd : BddAbove J := ⟨β, fun _ hx ↦ hx.2.1⟩
    let b := sSup J
    have hb_mem : b ∈ J :=
      (isClosed_interval_and α β (hclosed l hlS)).csSup_mem ⟨α, le_rfl, hlt.le, hαI⟩ hJ_bdd
    rcases eq_or_lt_of_le hb_mem.2.1 with hb_eq | hb_lt
    · have ⟨h1, h2⟩ := hseg l hlS α β hlt hαI (hb_eq ▸ hb_mem.2.2)
      exact ⟨h1.trans (Finset.single_le_sum (fun j _ ↦ hlen_nn j) hlS),
        h2.trans (Finset.single_le_sum (fun j _ ↦ hlen_nn j) hlS)⟩
    · have hIoc_cov : ∀ x ∈ Set.Ioo b β, ∃ j ∈ S.erase l, x ∈ I j := fun x ⟨hbx, hxβ⟩ ↦ by
        obtain ⟨j, hjS, hxI⟩ := hcov x (hb_mem.1.trans hbx.le) hxβ.le
        have hjl : j ≠ l := by
          rintro rfl
          linarith [le_csSup hJ_bdd (⟨hb_mem.1.trans hbx.le, hxβ.le, hxI⟩ : x ∈ J)]
        exact ⟨j, Finset.mem_erase.mpr ⟨hjl, hjS⟩, hxI⟩
      have hb_cov : ∀ x, b ≤ x → x ≤ β → ∃ j ∈ S.erase l, x ∈ I j := fun x hbx hxβ ↦ by
        rcases eq_or_lt_of_le hbx with rfl | hbx_lt
        · have hC : IsClosed (⋃ j ∈ S.erase l, I j) :=
            (S.erase l).finite_toSet.isClosed_biUnion fun j hj ↦
              hclosed j (Finset.mem_of_mem_erase hj)
          have hsub : Set.Ioo b β ⊆ ⋃ j ∈ S.erase l, I j := fun z hz ↦ by
            obtain ⟨j, hj, hzj⟩ := hIoc_cov z hz; exact Set.mem_biUnion hj hzj
          have hb_cl : b ∈ closure (Set.Ioo b β) := by
            rw [closure_Ioo hb_lt.ne]; exact ⟨le_rfl, hb_lt.le⟩
          simpa [Set.mem_iUnion] using hC.closure_subset_iff.mpr hsub hb_cl
        · rcases eq_or_lt_of_le hxβ with hx_eq | hxβ_lt
          · exact hcov x (hb_mem.1.trans hbx) hx_eq.le |>.imp fun j ⟨hjS, hxI⟩ ↦ by
              have hjl : j ≠ l := by
                rintro rfl
                linarith [le_csSup hJ_bdd (⟨hb_mem.1.trans hbx, hx_eq.le, hxI⟩ : x ∈ J)]
              exact ⟨Finset.mem_erase.mpr ⟨hjl, hjS⟩, hxI⟩
          · exact hIoc_cov x ⟨hbx_lt, hxβ_lt⟩
      obtain ⟨hrest1, hrest2⟩ := ih (S.erase l).card (hn ▸ Finset.card_erase_lt_of_mem hlS)
        (S.erase l) (fun j hj ↦ hclosed j (Finset.mem_of_mem_erase hj))
        (fun j hj ↦ hseg j (Finset.mem_of_mem_erase hj)) hb_lt.le hb_cov rfl
      have hpart1 : b - α ≤ len l ∧ |U b - U α| ≤ len l := by
        rcases eq_or_lt_of_le hb_mem.1 with h_eq | h_lt
        · simp [← h_eq, hlen_nn l]
        · exact hseg l hlS α b h_lt hαI hb_mem.2.2
      have hsum_eq : len l + ∑ j ∈ S.erase l, len j = ∑ j ∈ S, len j :=
        Finset.add_sum_erase S len hlS
      refine ⟨by linarith, ?_⟩
      calc |U β - U α| = |(U β - U b) + (U b - U α)| := by ring_nf
        _ ≤ |U β - U b| + |U b - U α| := abs_add_le _ _
        _ ≤ ∑ j ∈ S.erase l, len j + len l := add_le_add hrest2 hpart1.2
        _ = ∑ j ∈ S, len j := by linarith

private lemma minAffine_variation {r : ℕ} (S : Finset (Fin r)) (hS : S.Nonempty)
    (m q : Fin r → ℝ) (B₀ : ℝ) (len : Fin r → ℝ) (hlen_nn : ∀ l, 0 ≤ len l)
    {α β : ℝ} (hαβ : α ≤ β)
    (U : ℝ → ℝ) (hU : ∀ x, U x = min B₀ (S.inf' hS fun l ↦ m l * x + q l))
    (hstrict : ∀ x, α < x → x < β → U x < B₀)
    (hseg : ∀ l ∈ S, ∀ a b : ℝ, α ≤ a → a < b → b ≤ β →
      U a = m l * a + q l → U b = m l * b + q l →
      (∃ mid, a < mid ∧ mid < b ∧ U mid = m l * mid + q l ∧ U mid < B₀) →
      b - a ≤ len l ∧ |(m l * b + q l) - (m l * a + q l)| ≤ len l) :
    β - α ≤ ∑ l ∈ S, len l ∧ |U β - U α| ≤ ∑ l ∈ S, len l := by
  classical
  rcases eq_or_lt_of_le hαβ with rfl | hlt_αβ
  · simp [Finset.sum_nonneg fun l _ ↦ hlen_nn l]
  have hU_cont : Continuous U := by
    rw [show U = fun x ↦ min B₀ (S.inf' hS fun l ↦ m l * x + q l) from funext hU]
    exact continuous_const.min (continuous_finset_inf' S hS _ fun l _ ↦
      (continuous_const.mul continuous_id').add continuous_const)
  let I : Fin r → Set ℝ := fun l ↦ {x : ℝ | α ≤ x ∧ x ≤ β ∧ U x = m l * x + q l}
  have hclosed : ∀ l ∈ S, IsClosed (I l) := fun l _ ↦
    isClosed_interval_and α β
      (isClosed_eq hU_cont ((continuous_const.mul continuous_id').add continuous_const))
  have hconv : ∀ l ∈ S, ∀ a b x, a ∈ I l → b ∈ I l → a ≤ x → x ≤ b → x ∈ I l := by
    intro l hlS a b x ha hb hax hxb
    refine ⟨ha.1.trans hax, hxb.trans hb.2.1, ?_⟩
    rcases eq_or_lt_of_le (hax.trans hxb) with rfl | hab
    · rw [le_antisymm hxb hax]; exact ha.2.2
    · let θ := (x - a) / (b - a)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hab.le)
      have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one (sub_pos.mpr hab)).mpr (by linarith))
      have hx_eq : x = (1 - θ) * a + θ * b := by
        dsimp only [θ]; field_simp [(sub_pos.mpr hab).ne']; ring
      have hU_le : U x ≤ m l * x + q l := by
        rw [hU x]; exact (min_le_right _ _).trans (Finset.inf'_le _ hlS)
      have hU_ge : m l * x + q l ≤ U x := by
        rw [hU x]
        have h1 : m l * x + q l = (1 - θ) * U a + θ * U b := by
          rw [ha.2.2, hb.2.2, hx_eq]; ring
        refine le_min ?_ (Finset.le_inf' hS _ fun j hj ↦ ?_)
        · rw [h1]; nlinarith [show U a ≤ B₀ by rw [hU a]; exact min_le_left _ _,
            show U b ≤ B₀ by rw [hU b]; exact min_le_left _ _]
        · rw [h1, show m j * x + q j = (1 - θ) * (m j * a + q j) + θ * (m j * b + q j)
            by rw [hx_eq]; ring]
          have ha_le : U a ≤ m j * a + q j := by
            rw [hU a]; exact (min_le_right _ _).trans (Finset.inf'_le _ hj)
          have hb_le : U b ≤ m j * b + q j := by
            rw [hU b]; exact (min_le_right _ _).trans (Finset.inf'_le _ hj)
          nlinarith
      exact le_antisymm hU_le hU_ge
  have hcov_open : ∀ x ∈ Set.Ioo α β, ∃ l ∈ S, x ∈ I l := fun x ⟨hx1, hx2⟩ ↦ by
    have hUx := hstrict x hx1 hx2
    have hinf_lt : S.inf' hS (fun l ↦ m l * x + q l) < B₀ := by
      have hxU := hU x; rw [hxU] at hUx
      by_contra hge; push Not at hge; rw [min_eq_left hge] at hUx; exact lt_irrefl _ hUx
    obtain ⟨l, hlS, hleq⟩ := Finset.exists_mem_eq_inf' hS (fun l ↦ m l * x + q l)
    exact ⟨l, hlS, hx1.le, hx2.le, by rw [hU x, ← hleq, min_eq_right hinf_lt.le]⟩
  have hcov : ∀ x, α ≤ x → x ≤ β → ∃ l ∈ S, x ∈ I l := fun x hx1 hx2 ↦ by
    have hC : IsClosed (⋃ l ∈ S, I l) := S.finite_toSet.isClosed_biUnion hclosed
    have hsub : Set.Ioo α β ⊆ ⋃ l ∈ S, I l := fun z hz ↦ by
      obtain ⟨l, hlS, hzl⟩ := hcov_open z hz; exact Set.mem_biUnion hlS hzl
    rcases eq_or_lt_of_le hx1 with rfl | hx1'
    · simpa [Set.mem_iUnion] using hC.closure_subset_iff.mpr hsub
        (by rw [closure_Ioo hlt_αβ.ne]; exact ⟨le_rfl, hlt_αβ.le⟩)
    · rcases eq_or_lt_of_le hx2 with rfl | hx2'
      · simpa [Set.mem_iUnion] using hC.closure_subset_iff.mpr hsub
          (by rw [closure_Ioo hlt_αβ.ne]; exact ⟨hlt_αβ.le, le_rfl⟩)
      · exact hcov_open x ⟨hx1', hx2'⟩
  refine interval_cover_variation S I U len hlen_nn hclosed (fun l hlS a b hab ha hb ↦ ?_)
    hlt_αβ.le hcov
  let mid := (a + b) / 2
  have hmI := hconv l hlS a b mid ha hb
    (by dsimp only [mid]; linarith) (by dsimp only [mid]; linarith)
  have hseg' := hseg l hlS a b ha.1 hab hb.2.1 ha.2.2 hb.2.2 ⟨mid, by dsimp only [mid]; linarith,
    by dsimp only [mid]; linarith, hmI.2.2, hstrict mid (by dsimp only [mid]; linarith [ha.1])
      (by dsimp only [mid]; linarith [hb.2.1])⟩
  exact ⟨hseg'.1, by rw [ha.2.2, hb.2.2]; exact hseg'.2⟩

private lemma neg_sup'_eq_inf'_neg {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) :
    -(S.sup' hS f) = S.inf' hS (fun a ↦ -f a) :=
  le_antisymm (Finset.le_inf' hS _ fun _ ha ↦ neg_le_neg (Finset.le_sup' f ha))
    (le_neg.mp (Finset.sup'_le hS _ fun _ ha ↦ le_neg.mp (Finset.inf'_le (fun a ↦ -f a) ha)))

private lemma seg_bounds_of_dynamic {r : ℕ} {dirs : Fin r → Fin 2 → ℤ} {k : ℕ}
    {c : Fin r → ℤ} {l : Fin r} {a b ya yb mid ym : ℝ}
    (ha : ![a, ya] ∈ edgeSeg dirs k c l) (hb : ![b, yb] ∈ edgeSeg dirs k c l)
    (hm : ![mid, ym] ∈ edgeSeg dirs k c l) (hab : a < b)
    (hm0 : 0 < mid) (hmk : mid < (k : ℝ)) (hm1 : 0 < ym) (hmk1 : ym < (k : ℝ)) :
    b - a ≤ edgeLen dirs k c l ∧ |yb - ya| ≤ edgeLen dirs k c l := by
  have hdyn : IsDynamicEdge dirs k c l := ⟨![a, ya], ![b, yb], ha, hb,
    fun h ↦ by have := congrArg (· 0) h; simp at this; linarith,
    ![mid, ym], hm, by simp [hm0], by simp [hmk], by simp [hm1], by simp [hmk1]⟩
  have hdist := euclidDist2_le_edgeLen hdyn ha hb
  have h0 := abs_sub_le_euclidDist2_zero ![a, ya] ![b, yb]
  have h1 := abs_sub_le_euclidDist2_one ![a, ya] ![b, yb]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_sub_comm a b,
    abs_of_nonneg (sub_nonneg.mpr hab.le), abs_sub_comm ya yb] at h0 h1
  exact ⟨h0.trans hdist, h1.trans hdist⟩

private lemma upperEnv_variation {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ) (c : Fin r → ℤ)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ (k : ℝ))
    (hLU : ∀ x, α ≤ x → x ≤ β → lowerEnv dirs c x ≤ upperEnv dirs k c x)
    (h0 : ∀ x, α ≤ x → x ≤ β → ∀ l, dirs l 1 = 0 → (c l : ℝ) ≤ (dirs l 0 : ℝ) * x)
    (hstrict : ∀ x, α < x → x < β →
      lowerEnv dirs c x < upperEnv dirs k c x ∧ upperEnv dirs k c x < (k : ℝ)) :
    β - α ≤ ∑ l with dirs l 1 < 0, edgeLen dirs k c l ∧
      |upperEnv dirs k c β - upperEnv dirs k c α| ≤ ∑ l with dirs l 1 < 0, edgeLen dirs k c l := by
  let S := Finset.univ.filter fun l ↦ dirs l 1 < 0
  rcases S.eq_empty_or_nonempty with hS | hS
  · rcases eq_or_lt_of_le hαβ with rfl | _
    · exact ⟨by simp [Finset.sum_nonneg fun l _ ↦ edgeLen_nonneg dirs k c l],
        by simpa using Finset.sum_nonneg fun l _ ↦ edgeLen_nonneg dirs k c l⟩
    · exfalso; have hmid := (hstrict ((α + β) / 2) (by linarith) (by linarith)).2
      have hUeq : upperEnv dirs k c ((α + β) / 2) = (k : ℝ) := by
        dsimp only [upperEnv]
        rw [dite_eq_right (by simpa [S, Finset.not_nonempty_iff_eq_empty] using hS)]
      linarith
  refine minAffine_variation S hS
    (fun l ↦ (dirs l 0 : ℝ) / (-(dirs l 1 : ℝ))) (fun l ↦ -(c l : ℝ) / (-(dirs l 1 : ℝ)))
    (k : ℝ) (edgeLen dirs k c) (edgeLen_nonneg dirs k c) hαβ (upperEnv dirs k c) ?_
    (fun x hx1 hx2 ↦ (hstrict x hx1 hx2).2) ?_
  · intro x; dsimp only [upperEnv]; rw [dite_eq_left hS]
    congr 1; exact Finset.inf'_congr hS rfl fun l _ ↦ by dsimp only [upperLine]; ring
  · intro l hlS a b ha hab hb hUa hUb ⟨mid, hm1, hm2, hUmid, hmid_lt⟩
    have hv_nz : (dirs l 1 : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hlS).2.ne
    have hpt : ∀ x, α ≤ x → x ≤ β → upperEnv dirs k c x =
        (dirs l 0 : ℝ) / (-(dirs l 1 : ℝ)) * x + -(c l : ℝ) / (-(dirs l 1 : ℝ)) →
        ![x, upperEnv dirs k c x] ∈ edgeSeg dirs k c l := fun x hx1 hx2 hUx ↦ by
      refine ⟨(mem_starPolyhedron_iff_envelopes dirs k c x _).mpr
        ⟨by linarith, by linarith, hLU x hx1 hx2, le_rfl, h0 x hx1 hx2⟩, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hUx]; field_simp [hv_nz]; ring
    have hseg := seg_bounds_of_dynamic (hpt a (by linarith) (by linarith) hUa)
      (hpt b (by linarith) (by linarith) hUb) (hpt mid (by linarith) (by linarith) hUmid)
      hab (by linarith) (by linarith)
      ((zero_le_lowerEnv dirs c mid).trans_lt (hstrict mid (by linarith) (by linarith)).1) hmid_lt
    exact ⟨hseg.1, by rw [← hUa, ← hUb]; exact hseg.2⟩

private lemma lowerEnv_variation {r : ℕ} (dirs : Fin r → Fin 2 → ℤ) (k : ℕ) (c : Fin r → ℤ)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ (k : ℝ))
    (hLU : ∀ x, α ≤ x → x ≤ β → lowerEnv dirs c x ≤ upperEnv dirs k c x)
    (h0 : ∀ x, α ≤ x → x ≤ β → ∀ l, dirs l 1 = 0 → (c l : ℝ) ≤ (dirs l 0 : ℝ) * x)
    (hstrict : ∀ x, α < x → x < β →
      0 < lowerEnv dirs c x ∧ lowerEnv dirs c x < upperEnv dirs k c x) :
    β - α ≤ ∑ l with 0 < dirs l 1, edgeLen dirs k c l ∧
      |lowerEnv dirs c β - lowerEnv dirs c α| ≤ ∑ l with 0 < dirs l 1, edgeLen dirs k c l := by
  let S := Finset.univ.filter fun l ↦ 0 < dirs l 1
  rcases S.eq_empty_or_nonempty with hS | hS
  · rcases eq_or_lt_of_le hαβ with rfl | _
    · exact ⟨by simp [Finset.sum_nonneg fun l _ ↦ edgeLen_nonneg dirs k c l],
        by simpa using Finset.sum_nonneg fun l _ ↦ edgeLen_nonneg dirs k c l⟩
    · exfalso; have hmid := (hstrict ((α + β) / 2) (by linarith) (by linarith)).1
      have hLeq : lowerEnv dirs c ((α + β) / 2) = 0 := by
        dsimp only [lowerEnv]
        rw [dite_eq_right (by simpa [S, Finset.not_nonempty_iff_eq_empty] using hS)]
      linarith
  have hneg_var := minAffine_variation S hS
    (fun l ↦ (dirs l 0 : ℝ) / (dirs l 1 : ℝ)) (fun l ↦ -(c l : ℝ) / (dirs l 1 : ℝ))
    (0 : ℝ) (edgeLen dirs k c) (edgeLen_nonneg dirs k c) hαβ (fun x ↦ -lowerEnv dirs c x) ?_
    (fun x hx1 hx2 ↦ by linarith [(hstrict x hx1 hx2).1]) ?_
  · refine ⟨hneg_var.1, ?_⟩
    have habs : |lowerEnv dirs c β - lowerEnv dirs c α| =
        |-lowerEnv dirs c β - -lowerEnv dirs c α| := by rw [← abs_neg]; congr 1; ring
    exact habs ▸ hneg_var.2
  · intro x; dsimp only [lowerEnv]; rw [dite_eq_left hS]
    have hmax : -max (0 : ℝ) (S.sup' hS fun l ↦ lowerLine dirs c l x) =
        min 0 (-(S.sup' hS fun l ↦ lowerLine dirs c l x)) := by
      rcases le_total (0 : ℝ) (S.sup' hS fun l ↦ lowerLine dirs c l x) with h | h <;>
        simp [h]
    rw [hmax, neg_sup'_eq_inf'_neg]
    congr 1; exact Finset.inf'_congr hS rfl fun l _ ↦ by dsimp only [lowerLine]; ring
  · intro l hlS a b ha hab hb hLa hLb ⟨mid, hm1, hm2, hLmid, _⟩
    have hv_nz : (dirs l 1 : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hlS).2.ne'
    have hpt : ∀ x, α ≤ x → x ≤ β → -lowerEnv dirs c x =
        (dirs l 0 : ℝ) / (dirs l 1 : ℝ) * x + -(c l : ℝ) / (dirs l 1 : ℝ) →
        ![x, lowerEnv dirs c x] ∈ edgeSeg dirs k c l := fun x hx1 hx2 hLx ↦ by
      refine ⟨(mem_starPolyhedron_iff_envelopes dirs k c x _).mpr
        ⟨by linarith, by linarith, le_rfl, hLU x hx1 hx2, h0 x hx1 hx2⟩, ?_⟩
      have hLx' : lowerEnv dirs c x =
          -((dirs l 0 : ℝ) / (dirs l 1 : ℝ) * x + -(c l : ℝ) / (dirs l 1 : ℝ)) := by linarith
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hLx']; field_simp [hv_nz]; ring
    have hLU_m := hstrict mid (by linarith) (by linarith)
    have hseg := seg_bounds_of_dynamic (hpt a (by linarith) (by linarith) hLa)
      (hpt b (by linarith) (by linarith) hLb) (hpt mid (by linarith) (by linarith) hLmid)
      hab (by linarith) (by linarith) hLU_m.1 (hLU_m.2.trans_le (upperEnv_le_k dirs k c mid))
    have heq : |(dirs l 0 : ℝ) / (dirs l 1 : ℝ) * b + -(c l : ℝ) / (dirs l 1 : ℝ) -
        ((dirs l 0 : ℝ) / (dirs l 1 : ℝ) * a + -(c l : ℝ) / (dirs l 1 : ℝ))| =
        |lowerEnv dirs c b - lowerEnv dirs c a| := by
      rw [← hLa, ← hLb, ← abs_neg]; congr 1; ring
    exact ⟨hseg.1, heq ▸ hseg.2⟩

private lemma starPolyhedron_convex {r : ℕ} {dirs : Fin r → Fin 2 → ℤ} {k : ℕ}
    {c : Fin r → ℤ} {p q : Fin 2 → ℝ} (hp : p ∈ starPolyhedron dirs k c)
    (hq : q ∈ starPolyhedron dirs k c) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (fun j ↦ (1 - θ) * p j + θ * q j) ∈ starPolyhedron dirs k c := by
  have hp' := mem_starPolyhedron.mp hp; have hq' := mem_starPolyhedron.mp hq
  refine mem_starPolyhedron.mpr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, fun l ↦ ?_⟩
  have h1 := hp'.2.2.2.2 l; have h2 := hq'.2.2.2.2 l; nlinarith

private lemma exists_dom_gt {r : ℕ} {dirs : Fin r → Fin 2 → ℤ}
    (hgcd : ∀ l, Int.gcd (dirs l 0) (dirs l 1) = 1)
    (hneg : ∀ l, dirs l 0 < 0 ∨ dirs l 1 < 0) {k : ℕ} {c : Fin r → ℤ} {x : ℝ}
    (hxk : x < (k : ℝ)) (hLU : lowerEnv dirs c x < upperEnv dirs k c x)
    (h0 : ∀ l : Fin r, dirs l 1 = 0 → (c l : ℝ) < (dirs l 0 : ℝ) * x) :
    ∃ x₁, x < x₁ ∧ x₁ ≤ (k : ℝ) ∧ lowerEnv dirs c x₁ ≤ upperEnv dirs k c x₁ ∧
      ∀ l : Fin r, dirs l 1 = 0 → (c l : ℝ) ≤ (dirs l 0 : ℝ) * x₁ := by
  classical
  have hgcd1 : ∀ l, dirs l 1 = 0 → dirs l 0 = -1 := fun l hl0 ↦ by
    have := (hneg l).resolve_right (by omega)
    have := hgcd l; rw [hl0, Int.gcd_zero_right] at *; omega
  obtain ⟨_, b, ⟨_, hxb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_lt (continuous_lowerEnv dirs c) (continuous_upperEnv dirs k c)).mem_nhds hLU)
  let S0 := Finset.univ.filter fun l : Fin r ↦ dirs l 1 = 0
  let x₁ : ℝ := min (min ((x + b) / 2) (k : ℝ))
    (if h : S0.Nonempty then S0.inf' h fun l ↦ -(c l : ℝ) else (k : ℝ))
  have hx₁_gt : x < x₁ := by
    refine lt_min (lt_min (by linarith) hxk) ?_
    split_ifs with hs0
    · refine (Finset.lt_inf'_iff hs0).mpr fun l hl ↦ ?_
      have hcl := h0 l (Finset.mem_filter.mp hl).2
      rw [hgcd1 l (Finset.mem_filter.mp hl).2] at hcl; push_cast at hcl; linarith
    · exact hxk
  refine ⟨x₁, hx₁_gt, (min_le_left _ _).trans (min_le_right _ _), ?_, fun l hl0 ↦ ?_⟩
  · exact (hab ⟨by linarith, lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
      (by linarith)⟩).le
  · have hl : l ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl0⟩
    have hx₁_le : x₁ ≤ -(c l : ℝ) := (min_le_right _ _).trans
      (by rw [dite_eq_left ⟨l, hl⟩]; exact Finset.inf'_le _ hl)
    rw [hgcd1 l hl0]; push_cast; linarith

/-- Boundary structure of `P_k(c)` at halting when `k ≥ starConst dirs` and `∀ l, c l < 0`: either
`P_k(c) ⊆ [0, C_star)^2`, or `P_k(c)` meets both `{y = k}` and `{x = k}` with all endpoints within
`C_star` of the corners and every dynamic edge having one of the three sign patterns
`(u > 0, v < 0)`, `(u < 0, v < 0)`, or `(u < 0, v > 0)`. -/
theorem starPolyhedron_cases {r : ℕ} {dirs : Fin r → Fin 2 → ℤ}
    (hgcd : ∀ l, Int.gcd (dirs l 0) (dirs l 1) = 1)
    (hneg : ∀ l, dirs l 0 < 0 ∨ dirs l 1 < 0)
    {k : ℕ} (hk : starConst dirs ≤ k) {c : Fin r → ℤ} (hc_neg : ∀ l, c l < 0)
    (hno : ∀ l, IsDynamicEdge dirs k c l → ¬ HasInnerIntPoint (edgeSeg dirs k c l)) :
    (∀ p ∈ starPolyhedron dirs k c, p 0 < (starConst dirs : ℝ) ∧ p 1 < (starConst dirs : ℝ)) ∨
    (∃ xTopL xTopR xRight yRightB yRightT : ℝ,
      0 ≤ xTopL ∧ xTopL < (starConst dirs : ℝ) ∧
      (k : ℝ) - (starConst dirs : ℝ) < xTopR ∧ xTopR ≤ (k : ℝ) ∧
      (k : ℝ) - (starConst dirs : ℝ) < xRight ∧ xRight ≤ (k : ℝ) ∧
      0 ≤ yRightB ∧ yRightB < (starConst dirs : ℝ) ∧
      (k : ℝ) - (starConst dirs : ℝ) < yRightT ∧ yRightT ≤ (k : ℝ) ∧
      ![xTopL, (k : ℝ)] ∈ starPolyhedron dirs k c ∧
      ![xTopR, (k : ℝ)] ∈ starPolyhedron dirs k c ∧
      ![(k : ℝ), yRightB] ∈ starPolyhedron dirs k c ∧
      ![(k : ℝ), yRightT] ∈ starPolyhedron dirs k c ∧
      ![xRight, 0] ∈ starPolyhedron dirs k c ∧
      ∀ l, IsDynamicEdge dirs k c l →
        (0 < dirs l 0 ∧ dirs l 1 < 0) ∨ (dirs l 0 < 0 ∧ dirs l 1 < 0) ∨
        (dirs l 0 < 0 ∧ 0 < dirs l 1)) := by
  classical
  have hk_pos : 0 < k := lt_of_lt_of_le (starConst_pos dirs) hk
  have hk_real : (starConst dirs : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsum_lt := sum_edgeLen_lt_starConst hgcd k c hno
  let Dom : Set ℝ := {x : ℝ | 0 ≤ x ∧ x ≤ (k : ℝ) ∧ lowerEnv dirs c x ≤ upperEnv dirs k c x ∧
    ∀ l : Fin r, dirs l 1 = 0 → (c l : ℝ) ≤ (dirs l 0 : ℝ) * x}
  have h0_mem : (0 : ℝ) ∈ Dom := ⟨le_rfl, Nat.cast_nonneg k,
    by rw [lowerEnv_zero hc_neg]; exact (upperEnv_pos_at_zero hk_pos hc_neg).le,
    fun l _ ↦ by rw [mul_zero]; exact_mod_cast (hc_neg l).le⟩
  have hDom_bdd : BddAbove Dom := ⟨(k : ℝ), fun _ hx ↦ hx.2.1⟩
  have hDom_closed : IsClosed Dom := by
    have h1 : IsClosed {x : ℝ | ∀ l : Fin r, dirs l 1 = 0 → (c l : ℝ) ≤ (dirs l 0 : ℝ) * x} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun l ↦ ?_
      by_cases hl : dirs l 1 = 0
      · simpa [hl] using isClosed_le (continuous_const : Continuous fun _ : ℝ ↦ (c l : ℝ))
          (continuous_const.mul continuous_id')
      · simp [hl]
    exact isClosed_interval_and 0 (k : ℝ)
      ((isClosed_le (continuous_lowerEnv dirs c) (continuous_upperEnv dirs k c)).inter h1)
  let xMax : ℝ := sSup Dom
  have hxMax_mem : xMax ∈ Dom := hDom_closed.csSup_mem ⟨0, h0_mem⟩ hDom_bdd
  have hxMax_pos : 0 < xMax := by
    obtain ⟨x₁, hx₁_pos, hx₁k, hx₁_LU, hx₁_0⟩ := exists_dom_gt hgcd hneg
      (Nat.cast_pos.mpr hk_pos)
      (by rw [lowerEnv_zero hc_neg]; exact upperEnv_pos_at_zero hk_pos hc_neg)
      (fun l _ ↦ by rw [mul_zero]; exact_mod_cast hc_neg l)
    exact lt_of_lt_of_le hx₁_pos (le_csSup hDom_bdd ⟨hx₁_pos.le, hx₁k, hx₁_LU, hx₁_0⟩)
  have hp0L : ![0, (0 : ℝ)] ∈ starPolyhedron dirs k c :=
    (mem_starPolyhedron_iff_envelopes dirs k c 0 0).mpr ⟨le_rfl, Nat.cast_nonneg k,
      by rw [lowerEnv_zero hc_neg], (upperEnv_pos_at_zero hk_pos hc_neg).le, h0_mem.2.2.2⟩
  have hpM : ![xMax, lowerEnv dirs c xMax] ∈ starPolyhedron dirs k c :=
    (mem_starPolyhedron_iff_envelopes dirs k c xMax _).mpr
      ⟨hxMax_mem.1, hxMax_mem.2.1, le_rfl, hxMax_mem.2.2.1, hxMax_mem.2.2.2⟩
  have hconv_pt : ∀ x y₀, 0 ≤ x → x ≤ xMax → ![0, y₀] ∈ starPolyhedron dirs k c →
      ![x, (1 - x / xMax) * y₀ + (x / xMax) * lowerEnv dirs c xMax] ∈
        starPolyhedron dirs k c := fun x y₀ hx0 hxM hy₀ ↦ by
    have hvec : (fun j ↦ (1 - x / xMax) * ![0, y₀] j +
        (x / xMax) * ![xMax, lowerEnv dirs c xMax] j) =
        ![x, (1 - x / xMax) * y₀ + (x / xMax) * lowerEnv dirs c xMax] := by
      ext j; fin_cases j <;> simp [hxMax_pos.ne']
    exact hvec ▸ starPolyhedron_convex hy₀ hpM (div_nonneg hx0 hxMax_pos.le)
      ((div_le_one hxMax_pos).mpr hxM)
  have hIcc_mem : ∀ x, 0 ≤ x → x ≤ xMax → x ∈ Dom := fun x hx0 hxM ↦ by
    have h := (mem_starPolyhedron_iff_envelopes dirs k c x _).mp (hconv_pt x 0 hx0 hxM hp0L)
    exact ⟨hx0, h.2.1, h.2.2.1.trans h.2.2.2.1, h.2.2.2.2⟩
  have hIco_strict : ∀ x, 0 ≤ x → x < xMax → lowerEnv dirs c x < upperEnv dirs k c x :=
    fun x hx0 hxM ↦ by
      have hp0U : ![0, upperEnv dirs k c 0] ∈ starPolyhedron dirs k c :=
        (mem_starPolyhedron_iff_envelopes dirs k c 0 _).mpr ⟨le_rfl, Nat.cast_nonneg k,
          by rw [lowerEnv_zero hc_neg]; exact (upperEnv_pos_at_zero hk_pos hc_neg).le, le_rfl,
          h0_mem.2.2.2⟩
      have hL := ((mem_starPolyhedron_iff_envelopes dirs k c x _).mp
        (hconv_pt x 0 hx0 hxM.le hp0L)).2.2.1
      have hU := ((mem_starPolyhedron_iff_envelopes dirs k c x _).mp
        (hconv_pt x _ hx0 hxM.le hp0U)).2.2.2.1
      simp only [mul_zero, zero_add] at hL
      have hpos : 0 < (1 - x / xMax) * upperEnv dirs k c 0 :=
        mul_pos (sub_pos.mpr ((div_lt_one hxMax_pos).mpr hxM)) (upperEnv_pos_at_zero hk_pos hc_neg)
      linarith
  have hsum_split : (∑ l with dirs l 1 < 0, edgeLen dirs k c l) +
      (∑ l with dirs l 1 = 0, edgeLen dirs k c l) +
      (∑ l with 0 < dirs l 1, edgeLen dirs k c l) = ∑ l : Fin r, edgeLen dirs k c l := by
    have h12 : Disjoint (Finset.univ.filter fun l : Fin r ↦ dirs l 1 < 0)
        (Finset.univ.filter fun l : Fin r ↦ dirs l 1 = 0) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ absurd h2 h1.ne
    have h123 : Disjoint ((Finset.univ.filter fun l : Fin r ↦ dirs l 1 < 0) ∪
        (Finset.univ.filter fun l : Fin r ↦ dirs l 1 = 0))
        (Finset.univ.filter fun l : Fin r ↦ 0 < dirs l 1) :=
      Finset.disjoint_left.mpr fun _ hl h3 ↦ by
        rcases Finset.mem_union.mp hl with h1 | h2
        · exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h3).2
        · exact (Finset.mem_filter.mp h3).2.ne' (Finset.mem_filter.mp h2).2
    rw [← Finset.sum_union h12, ← Finset.sum_union h123]
    congr 1; ext l; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ by omega⟩
  have hxMax_vert : xMax < (k : ℝ) →
      upperEnv dirs k c xMax - lowerEnv dirs c xMax ≤
        ∑ l with dirs l 1 = 0, edgeLen dirs k c l := fun hxM_lt ↦ by
    rcases eq_or_lt_of_le hxMax_mem.2.2.1 with hLU_eq | hLU_lt
    · rw [hLU_eq, sub_self]; exact Finset.sum_nonneg fun l _ ↦ edgeLen_nonneg dirs k c l
    · have hex_vert : ∃ l₀ : Fin r, dirs l₀ 1 = 0 ∧ (c l₀ : ℝ) = (dirs l₀ 0 : ℝ) * xMax := by
        by_contra hnone; push Not at hnone
        obtain ⟨x₁, hx₁_gt, hx₁k, hx₁_LU, hx₁_0⟩ := exists_dom_gt hgcd hneg hxM_lt
          hLU_lt fun l hl0 ↦ lt_of_le_of_ne (hxMax_mem.2.2.2 l hl0) (hnone l hl0)
        linarith [le_csSup hDom_bdd ⟨by linarith, hx₁k, hx₁_LU, hx₁_0⟩]
      obtain ⟨l₀, hl₀1, hl₀_eq⟩ := hex_vert
      have hpt : ∀ y, lowerEnv dirs c xMax ≤ y → y ≤ upperEnv dirs k c xMax →
          ![xMax, y] ∈ edgeSeg dirs k c l₀ := fun y hy1 hy2 ↦
        ⟨(mem_starPolyhedron_iff_envelopes dirs k c xMax y).mpr
          ⟨hxMax_mem.1, hxMax_mem.2.1, hy1, hy2, hxMax_mem.2.2.2⟩, by simp [hl₀1, ← hl₀_eq]⟩
      let pL := ![xMax, lowerEnv dirs c xMax]
      let pU := ![xMax, upperEnv dirs k c xMax]
      let midy := (lowerEnv dirs c xMax + upperEnv dirs k c xMax) / 2
      have hdyn : IsDynamicEdge dirs k c l₀ := ⟨pL, pU, hpt _ le_rfl hLU_lt.le,
        hpt _ hLU_lt.le le_rfl,
        fun h ↦ by have := congrArg (· 1) h; simp [pL, pU] at this; linarith,
        ![xMax, midy], hpt midy (by dsimp only [midy]; linarith) (by dsimp only [midy]; linarith),
        by simp only [Matrix.cons_val_zero]; exact hxMax_pos,
        by simp only [Matrix.cons_val_zero]; exact hxM_lt,
        by simp only [Matrix.cons_val_one, Matrix.cons_val_zero, midy]
           linarith [zero_le_lowerEnv dirs c xMax],
        by simp only [Matrix.cons_val_one, Matrix.cons_val_zero, midy]
           linarith [upperEnv_le_k dirs k c xMax]⟩
      have h1 := (abs_sub_le_euclidDist2_one pL pU).trans (euclidDist2_le_edgeLen hdyn
        (hpt _ le_rfl hLU_lt.le) (hpt _ hLU_lt.le le_rfl))
      simp only [pL, pU, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hLU_lt)] at h1
      exact h1.trans (Finset.single_le_sum (f := edgeLen dirs k c)
        (fun l _ ↦ edgeLen_nonneg dirs k c l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀1⟩))
  have hvar_U : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ xMax →
      (∀ x, a < x → x < b → upperEnv dirs k c x < (k : ℝ)) →
      b - a ≤ ∑ l with dirs l 1 < 0, edgeLen dirs k c l ∧
        |upperEnv dirs k c b - upperEnv dirs k c a| ≤
          ∑ l with dirs l 1 < 0, edgeLen dirs k c l := fun ha hab hb hU ↦
    upperEnv_variation dirs k c ha hab (hb.trans hxMax_mem.2.1)
      (fun x hx1 hx2 ↦ (hIcc_mem x (ha.trans hx1) (hx2.trans hb)).2.2.1)
      (fun x hx1 hx2 ↦ (hIcc_mem x (ha.trans hx1) (hx2.trans hb)).2.2.2)
      fun x hx1 hx2 ↦ ⟨hIco_strict x (ha.trans hx1.le) (hx2.trans_le hb), hU x hx1 hx2⟩
  have hlow_zero_var : ∀ β : ℝ, 0 ≤ β → β ≤ xMax →
      let Z : Set ℝ := {x : ℝ | 0 ≤ x ∧ x ≤ β ∧ lowerEnv dirs c x = 0}
      β - sSup Z ≤ ∑ l with 0 < dirs l 1, edgeLen dirs k c l ∧
        lowerEnv dirs c β ≤ ∑ l with 0 < dirs l 1, edgeLen dirs k c l ∧
        0 ≤ sSup Z ∧ sSup Z ≤ β := fun β hβ0 hβM ↦ by
    let Z : Set ℝ := {x : ℝ | 0 ≤ x ∧ x ≤ β ∧ lowerEnv dirs c x = 0}
    have hZ_bdd : BddAbove Z := ⟨β, fun _ hx ↦ hx.2.1⟩
    have hZ_closed : IsClosed Z :=
      isClosed_interval_and 0 β (isClosed_eq (continuous_lowerEnv dirs c) continuous_const)
    let xL := sSup Z
    have hxL_mem : xL ∈ Z := hZ_closed.csSup_mem ⟨0, le_rfl, hβ0, lowerEnv_zero hc_neg⟩ hZ_bdd
    have hvar := lowerEnv_variation dirs k c hxL_mem.1 hxL_mem.2.1 (hβM.trans hxMax_mem.2.1)
      (fun x hx1 hx2 ↦ (hIcc_mem x (hxL_mem.1.trans hx1) (hx2.trans hβM)).2.2.1)
      (fun x hx1 hx2 ↦ (hIcc_mem x (hxL_mem.1.trans hx1) (hx2.trans hβM)).2.2.2)
      fun x hx1 hx2 ↦ ⟨by
        rcases eq_or_lt_of_le (zero_le_lowerEnv dirs c x) with h0 | hpos
        · exfalso; linarith [le_csSup hZ_bdd (⟨hxL_mem.1.trans hx1.le, hx2.le, h0.symm⟩ : x ∈ Z)]
        · exact hpos, hIco_strict x (hxL_mem.1.trans hx1.le) (hx2.trans_le hβM)⟩
    have hsub : lowerEnv dirs c β ≤ |lowerEnv dirs c β - lowerEnv dirs c xL| := by
      rw [hxL_mem.2.2, sub_zero, abs_of_nonneg (zero_le_lowerEnv dirs c β)]
    exact ⟨hvar.1, hsub.trans hvar.2, hxL_mem.1, hxL_mem.2.1⟩
  have hle_neg : ∑ l with dirs l 1 < 0, edgeLen dirs k c l ≤ ∑ l : Fin r, edgeLen dirs k c l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun l _ _ ↦ edgeLen_nonneg dirs k c l
  have hle_pos : ∑ l with 0 < dirs l 1, edgeLen dirs k c l ≤ ∑ l : Fin r, edgeLen dirs k c l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun l _ _ ↦ edgeLen_nonneg dirs k c l
  by_cases hreach : ∃ x ∈ Dom, upperEnv dirs k c x = (k : ℝ)
  · right
    let Top : Set ℝ := {x ∈ Dom | upperEnv dirs k c x = (k : ℝ)}
    have hTop_closed : IsClosed Top :=
      hDom_closed.inter (isClosed_eq (continuous_upperEnv dirs k c) continuous_const)
    have hTop_lt : ∀ {a b : ℝ}, (∀ x ∈ Top, a < x → x < b → False) →
        ∀ x, 0 ≤ x → x ≤ xMax → a < x → x < b → upperEnv dirs k c x < (k : ℝ) :=
      fun hno x hx0 hxM hx1 hx2 ↦ lt_of_le_of_ne (upperEnv_le_k dirs k c x) fun hEq ↦
        hno x ⟨hIcc_mem x hx0 hxM, hEq⟩ hx1 hx2
    have hxMax_eq : xMax = (k : ℝ) := by
      by_contra hne
      have hxM_lt : xMax < (k : ℝ) := lt_of_le_of_ne hxMax_mem.2.1 hne
      have hTop_bddM : BddAbove Top := ⟨xMax, fun _ hx ↦ le_csSup hDom_bdd hx.1⟩
      let xTopR := sSup Top
      have hxTopR_mem : xTopR ∈ Top := hTop_closed.csSup_mem hreach hTop_bddM
      have hvarU := hvar_U hxTopR_mem.1.1 (le_csSup hDom_bdd hxTopR_mem.1) le_rfl
        fun x hx1 hx2 ↦ hTop_lt (fun _ hx _ hx2' ↦ by linarith [le_csSup hTop_bddM hx])
          x (hxTopR_mem.1.1.trans hx1.le) hx2.le hx1 hx2
      have hk_sub : (k : ℝ) - upperEnv dirs k c xMax ≤
          |upperEnv dirs k c xMax - upperEnv dirs k c xTopR| := by
        rw [hxTopR_mem.2, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (upperEnv_le_k dirs k c xMax))]
      linarith [hk_sub.trans hvarU.2, hxMax_vert hxM_lt,
        (hlow_zero_var xMax hxMax_pos.le le_rfl).2.1, hsum_lt, hsum_split]
    let xTopL := sInf Top
    let xTopR := sSup Top
    have hTop_bddB : BddBelow Top := ⟨0, fun _ hx ↦ hx.1.1⟩
    have hTop_bddA : BddAbove Top := ⟨(k : ℝ), fun _ hx ↦ hx.1.2.1⟩
    have hxTopL_mem : xTopL ∈ Top := hTop_closed.csInf_mem hreach hTop_bddB
    have hxTopR_mem : xTopR ∈ Top := hTop_closed.csSup_mem hreach hTop_bddA
    have hvar_L := hvar_U le_rfl hxTopL_mem.1.1 (hxTopL_mem.1.2.1.trans hxMax_eq.symm.le)
      fun x hx1 hx2 ↦ hTop_lt (fun _ hx hx1' _ ↦ by linarith [csInf_le hTop_bddB hx])
        x hx1.le (hx2.le.trans (hxTopL_mem.1.2.1.trans hxMax_eq.symm.le)) hx1 hx2
    have hvar_R := hvar_U hxTopR_mem.1.1 (hxMax_eq ▸ hxTopR_mem.1.2.1) hxMax_eq.symm.le
      fun x hx1 hx2 ↦ hTop_lt (fun _ hx hx1' _ ↦ by linarith [le_csSup hTop_bddA hx])
        x (hxTopR_mem.1.1.trans hx1.le) (hxMax_eq ▸ hx2.le) hx1 hx2
    have hsub_R : (k : ℝ) - upperEnv dirs k c (k : ℝ) ≤
        |upperEnv dirs k c (k : ℝ) - upperEnv dirs k c xTopR| := by
      rw [hxTopR_mem.2, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (upperEnv_le_k dirs k c k))]
    have hvar_R2 : |upperEnv dirs k c (k : ℝ) - upperEnv dirs k c xTopR| ≤
        ∑ l with dirs l 1 < 0, edgeLen dirs k c l := hxMax_eq ▸ hvar_R.2
    let Z : Set ℝ := {x : ℝ | 0 ≤ x ∧ x ≤ (k : ℝ) ∧ lowerEnv dirs c x = 0}
    let xRight := sSup Z
    have hxRight_mem : xRight ∈ Z := (isClosed_interval_and 0 (k : ℝ)
      (isClosed_eq (continuous_lowerEnv dirs c) continuous_const)).csSup_mem
      ⟨0, le_rfl, Nat.cast_nonneg k, lowerEnv_zero hc_neg⟩ ⟨(k : ℝ), fun _ hx ↦ hx.2.1⟩
    have hvar_Bot := hlow_zero_var (k : ℝ) (Nat.cast_nonneg k) hxMax_eq.symm.le
    have hxRight_Dom := hIcc_mem xRight hxRight_mem.1 (hxMax_eq.symm ▸ hxRight_mem.2.1)
    have hk_Dom := hIcc_mem (k : ℝ) (Nat.cast_nonneg k) hxMax_eq.symm.le
    have hp_topL : ![xTopL, (k : ℝ)] ∈ starPolyhedron dirs k c :=
      (mem_starPolyhedron_iff_envelopes dirs k c xTopL k).mpr ⟨hxTopL_mem.1.1, hxTopL_mem.1.2.1,
        hxTopL_mem.1.2.2.1.trans hxTopL_mem.2.le, hxTopL_mem.2.symm.le, hxTopL_mem.1.2.2.2⟩
    have hp_rightB : ![(k : ℝ), lowerEnv dirs c k] ∈ starPolyhedron dirs k c :=
      (mem_starPolyhedron_iff_envelopes dirs k c k _).mpr
        ⟨hk_Dom.1, hk_Dom.2.1, le_rfl, hk_Dom.2.2.1, hk_Dom.2.2.2⟩
    refine ⟨xTopL, xTopR, xRight, lowerEnv dirs c k, upperEnv dirs k c k,
      hxTopL_mem.1.1, by linarith [hvar_L.1, hsum_lt], by linarith [hvar_R.1, hsum_lt],
      hxTopR_mem.1.2.1, by linarith [hvar_Bot.1, hsum_lt], hxRight_mem.2.1,
      zero_le_lowerEnv dirs c k, by linarith [hvar_Bot.2.1, hsum_lt],
      by linarith [hsub_R.trans hvar_R2, hsum_lt], upperEnv_le_k dirs k c k, hp_topL,
      (mem_starPolyhedron_iff_envelopes dirs k c xTopR k).mpr ⟨hxTopR_mem.1.1, hxTopR_mem.1.2.1,
        hxTopR_mem.1.2.2.1.trans hxTopR_mem.2.le, hxTopR_mem.2.symm.le, hxTopR_mem.1.2.2.2⟩,
      hp_rightB,
      (mem_starPolyhedron_iff_envelopes dirs k c k _).mpr
        ⟨hk_Dom.1, hk_Dom.2.1, hk_Dom.2.2.1, le_rfl, hk_Dom.2.2.2⟩,
      (mem_starPolyhedron_iff_envelopes dirs k c xRight 0).mpr ⟨hxRight_Dom.1, hxRight_Dom.2.1,
        hxRight_mem.2.2.le, hxRight_mem.2.2.symm.le.trans hxRight_Dom.2.2.1, hxRight_Dom.2.2.2⟩,
      fun l hdyn ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hr_mem, _⟩ := hdyn
    rcases lt_trichotomy (dirs l 1) 0 with hv_neg | hv_zero | hv_pos
    · rcases lt_trichotomy (dirs l 0) 0 with hu_neg | hu_zero | hu_pos
      · exact Or.inr (Or.inl ⟨hu_neg, hv_neg⟩)
      · exfalso
        have hgcd1 : dirs l 1 = -1 := by
          have := hgcd l; rw [hu_zero, Int.gcd_zero_left] at this; omega
        have hc_le := (mem_starPolyhedron.mp hp_topL).2.2.2.2 l
        have hreq := hr_mem.2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hu_zero, hgcd1, Int.cast_zero,
          zero_mul, zero_add, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hc_le hreq
        linarith
      · exact Or.inl ⟨hu_pos, hv_neg⟩
    · exfalso
      have hu_neg : dirs l 0 < 0 := (hneg l).resolve_right (by omega)
      have hgcd1 : dirs l 0 = -1 := by
        have := hgcd l; rw [hv_zero, Int.gcd_zero_right] at this; omega
      have hc_le := (mem_starPolyhedron.mp hp_rightB).2.2.2.2 l
      have hreq := hr_mem.2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hv_zero, hgcd1, Int.cast_zero,
        zero_mul, add_zero, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hc_le hreq
      linarith
    · exact Or.inr (Or.inr ⟨(hneg l).resolve_right (by omega), hv_pos⟩)
  · left
    push Not at hreach
    have hU_lt : ∀ x, 0 ≤ x → x ≤ xMax → upperEnv dirs k c x < (k : ℝ) := fun x hx0 hxM ↦
      lt_of_le_of_ne (upperEnv_le_k dirs k c x) (hreach x (hIcc_mem x hx0 hxM))
    have hvar_all := hvar_U le_rfl hxMax_pos.le le_rfl
      fun x hx1 hx2 ↦ hU_lt x hx1.le hx2.le
    have hxMax_lt : xMax < (k : ℝ) := by linarith [hvar_all.1, hsum_lt, hk_real]
    have hvert := hxMax_vert hxMax_lt
    have hlow := (hlow_zero_var xMax hxMax_pos.le le_rfl).2.1
    intro p hp
    have hp_vec : ![p 0, p 1] = p := by ext j; fin_cases j <;> rfl
    have hp_env := (mem_starPolyhedron_iff_envelopes dirs k c (p 0) (p 1)).mp (hp_vec ▸ hp)
    have hp0_le : p 0 ≤ xMax := le_csSup hDom_bdd
      ⟨hp_env.1, hp_env.2.1, hp_env.2.2.1.trans hp_env.2.2.2.1, hp_env.2.2.2.2⟩
    have hvar_p := (hvar_U hp_env.1 hp0_le le_rfl
      fun x hx1 hx2 ↦ hU_lt x (hp_env.1.trans hx1.le) hx2.le).2
    have h1 : upperEnv dirs k c (p 0) - upperEnv dirs k c xMax ≤
        |upperEnv dirs k c xMax - upperEnv dirs k c (p 0)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    exact ⟨by linarith [hvar_all.1, hsum_lt],
      by linarith [hp_env.2.2.2.1, h1, hvar_p, hvert, hlow, hsum_split, hsum_lt]⟩


end Papers.arxiv_2404_06440
