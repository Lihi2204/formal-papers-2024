module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Suk, Ethan Patrick White, "A note on
   the no-$(d+2)$-on-a-sphere problem", arXiv:2412.02866 (v1), https://arxiv.org/abs/2412.02866v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2412_02866.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# Lattice Points on Hyperplanes and Co-Hyperplanar Subset Counting

This module formalizes the integer-lattice hyperplane point-counting estimates and the
$O(n^{d^2 + d - 1})$ upper bound on co-hyperplanar $(d + 2)$-element subsets of $[n]^d$ for
Andrew Suk and Ethan Patrick White, *"A note on the no-$(d+2)$-on-a-sphere problem"*
(`arXiv:2412.02866v1`), under standard Lean axioms.

1. **Primitive integer normal vectors and Bézout representations**: we define `intHyperplaneCube`,
   the $\ell_\infty$ height `intSupNorm`, and primitive integer vectors `IsPrimitiveIntVec`
   ($\gcd_i |a_i| = 1$), proving that every primitive vector is nonzero and admits an integer
   dot-product representation $\sum_i a_i u_i = 1$.
2. **Modular-arithmetic lattice hyperplane bound**: for $d \ge 2$, any primitive vector
   $a \in \mathbb{Z}^d$ with $s = \|a\|_\infty \le n$ satisfies
   $|\{x \in \{1, \dots, n\}^d \mid \sum_i a_i x_i = 0\}| \le 3^d n^{d - 1} / s$, proved via
   coordinate projection and fiber counting in $(\mathbb{Z} / s\mathbb{Z})^{d - 1}$.
3. **Symmetric box spanning bound for arbitrary normal height**: when
   $S = \{x \in \{-n, \dots, n\}^d \mid \sum_i a_i x_i = 0\}$ spans a $(d - 1)$-dimensional real
   subspace for a primitive vector $a \in \mathbb{Z}^d$, extracting an integer basis from $S$ and
   reducing Bézout multiples modulo $S$ via fractional parts yields
   $|S| \cdot \|a\|_\infty \le ((2 d + 1) n)^{d - 1}$ for every $\|a\|_\infty \ge 1$.
4. **Co-hyperplanar $(d + 2)$-subset and $(d + 2)$-tuple upper bounds**: translating any
   co-hyperplanar $(d + 2)$-subset of $[n]^d$ ($d \ge 2$, $n \ge 1$) by one of its points,
   completing the $\mathbb{Q}$-span of the $d + 1$ integer difference vectors inside
   $\{-n, \dots, n\}^d$ to a $(d - 1)$-dimensional rational subspace, and summing over primitive
   normals $1 \le s \le ((2 d + 1) n)^{d - 1}$ yields `card_cohyperplanarSubsets_le`. Combining
   this with the degenerate boundary cases $d \in \{0, 1\}$ and $n = 0$, together with the exact
   $(d + 2)!$ permutation-fiber identity `card_cohyperplanarTuples`, yields
   `exists_cohyperplanarSubsets_bound` and `exists_cohyperplanarTuples_bound` for all
   $d, n \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2412_02866.intHyperplaneCube`: lattice points in $\{1, \dots, n\}^d$ orthogonal
  to an integer vector $a$.
* `Papers.arxiv_2412_02866.intSupNorm`: $\ell_\infty$ norm $\max_i |a_i|$ of $a \in \mathbb{Z}^d$.
* `Papers.arxiv_2412_02866.IsPrimitiveIntVec`,
  `Papers.arxiv_2412_02866.IsPrimitiveIntVec.exists_dotProduct_eq_one`: primitive integer vectors
  and their Bézout linear forms.
* `Papers.arxiv_2412_02866.card_intHyperplaneCube_le`,
  `Papers.arxiv_2412_02866.card_latticeCube_inter_intHyperplane_le`: the $3^d n^{d - 1} / s$
  upper bound on lattice hyperplane slices of $[n]^d$ when $s \le n$.
* `Papers.arxiv_2412_02866.intSymmBox`, `Papers.arxiv_2412_02866.intSymmHyperplane`,
  `Papers.arxiv_2412_02866.nat_card_intSymmHyperplane_mul_intSupNorm_le`,
  `Papers.arxiv_2412_02866.card_intSymmHyperplane_mul_intSupNorm_le`: centered integer box
  hyperplane bound valid for all $s \ge 1$.
* `Papers.arxiv_2412_02866.cohyperplanarSubsets`,
  `Papers.arxiv_2412_02866.cohyperplanarTuples`,
  `Papers.arxiv_2412_02866.card_cohyperplanarTuples`,
  `Papers.arxiv_2412_02866.exists_cohyperplanarSubsets_bound`,
  `Papers.arxiv_2412_02866.exists_cohyperplanarTuples_bound`: $O(n^{d^2 + d - 1})$ upper bounds
  on co-hyperplanar $(d + 2)$-subsets and injective $(d + 2)$-tuples in $[n]^d$ for all
  $d, n \in \mathbb{N}$.

## Source correspondence

From `main.tex` (`arXiv:2412.02866v1`), Section
`\label{proofhigherD}`:

* Lemma `\label{hyperplaneBound}` (lines 175--180, Balogh--White lattice hyperplane bound):
  `card_intHyperplaneCube_le` and `card_latticeCube_inter_intHyperplane_le` (proved unconditionally
  for $s \le n$ without requiring the $(d - 1)$-dimensional spanning assumption), together with
  `card_intSymmHyperplane_mul_intSupNorm_le` for arbitrary $s \ge 1$ under $(d - 1)$-dimensional
  spanning.
* Lemma `\label{cohyperplaneCount}` (lines 183--194, counting $(d + 2)$-tuples in $[n]^d$ on a
  common hyperplane): `cohyperplanarSubsets`, `cohyperplanarTuples`, `card_cohyperplanarTuples`,
  `card_cohyperplanarSubsets_le`, `exists_cohyperplanarSubsets_bound`, and
  `exists_cohyperplanarTuples_bound`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2412_02866

/-! ### 1. Integer Lattice Hyperplanes, $\ell_\infty$ Norm, and Primitive Normal Vectors -/

/-- The subset of the integer cube $\{1, \dots, n\}^d$ lying on the homogeneous hyperplane
$\sum_{i=1}^d a_i x_i = 0$. -/
def intHyperplaneCube (d n : ℕ) (a : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (intGridCube d n).filter fun x ↦ ∑ i : Fin d, a i * x i = 0

/-- Definitional unfolding of `intHyperplaneCube`. -/
theorem intHyperplaneCube_def (d n : ℕ) (a : Fin d → ℤ) :
    intHyperplaneCube d n a =
      (intGridCube d n).filter fun x ↦ ∑ i : Fin d, a i * x i = 0 := by
  rfl

/-- Membership characterization for `intHyperplaneCube`. -/
@[simp, grind =]
theorem mem_intHyperplaneCube {d n : ℕ} {a x : Fin d → ℤ} :
    x ∈ intHyperplaneCube d n a ↔
      x ∈ intGridCube d n ∧ ∑ i : Fin d, a i * x i = 0 := by
  simp [intHyperplaneCube]

/-- The $\ell_\infty$ norm $\max_{i} |a_i|$ of an integer vector $a \in \mathbb{Z}^d$. -/
def intSupNorm {d : ℕ} (a : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun i : Fin d ↦ (a i).natAbs

/-- Definitional unfolding of `intSupNorm`. -/
theorem intSupNorm_def {d : ℕ} (a : Fin d → ℤ) :
    intSupNorm a = Finset.univ.sup fun i : Fin d ↦ (a i).natAbs := by
  rfl

/-- Every coordinate absolute value $|a_i|$ is bounded above by `intSupNorm a`. -/
theorem natAbs_le_intSupNorm {d : ℕ} (a : Fin d → ℤ) (i : Fin d) :
    (a i).natAbs ≤ intSupNorm a :=
  Finset.le_sup (f := fun j : Fin d ↦ (a j).natAbs) (Finset.mem_univ i)

/-- For $d \ge 1$, some coordinate attains `intSupNorm a`. -/
theorem exists_natAbs_eq_intSupNorm {d : ℕ} (hd : 1 ≤ d) (a : Fin d → ℤ) :
    ∃ i : Fin d, (a i).natAbs = intSupNorm a := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j : Fin d ↦ (a j).natAbs)
  exact ⟨i, hi.symm⟩

/-- `intSupNorm a` vanishes if and only if $a = 0$. -/
@[simp]
theorem intSupNorm_eq_zero_iff {d : ℕ} (a : Fin d → ℤ) :
    intSupNorm a = 0 ↔ a = 0 := by
  rw [intSupNorm, ← Nat.le_zero, Finset.sup_le_iff, funext_iff]
  simp

/-- `intSupNorm a` is strictly positive if and only if $a \ne 0$. -/
theorem intSupNorm_pos_iff {d : ℕ} (a : Fin d → ℤ) :
    0 < intSupNorm a ↔ a ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, intSupNorm_eq_zero_iff]

/-- An integer vector $a \in \mathbb{Z}^d$ is primitive if $\gcd_{i} |a_i| = 1$. -/
def IsPrimitiveIntVec {d : ℕ} (a : Fin d → ℤ) : Prop :=
  Finset.univ.gcd (fun i : Fin d ↦ (a i).natAbs) = 1

/-- Definitional unfolding of `IsPrimitiveIntVec`. -/
theorem isPrimitiveIntVec_def {d : ℕ} (a : Fin d → ℤ) :
    IsPrimitiveIntVec a = (Finset.univ.gcd (fun i : Fin d ↦ (a i).natAbs) = 1) := by
  rfl

/-- Unfolding equivalence for `IsPrimitiveIntVec`. -/
@[simp, grind =]
theorem isPrimitiveIntVec_iff {d : ℕ} {a : Fin d → ℤ} :
    IsPrimitiveIntVec a ↔ Finset.univ.gcd (fun i : Fin d ↦ (a i).natAbs) = 1 := by
  rfl

/-- Every primitive integer vector is nonzero. -/
theorem IsPrimitiveIntVec.ne_zero {d : ℕ} {a : Fin d → ℤ} (ha : IsPrimitiveIntVec a) :
    a ≠ 0 := by
  rintro rfl
  have h0 : Finset.univ.gcd (fun i : Fin d ↦ ((0 : Fin d → ℤ) i).natAbs) = 0 :=
    Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
  rw [isPrimitiveIntVec_iff, h0] at ha
  exact zero_ne_one ha

/-- Every primitive integer vector has `1 ≤ intSupNorm a`. -/
theorem IsPrimitiveIntVec.intSupNorm_pos {d : ℕ} {a : Fin d → ℤ} (ha : IsPrimitiveIntVec a) :
    1 ≤ intSupNorm a :=
  (intSupNorm_pos_iff a).mpr ha.ne_zero

private lemma exists_linear_comb_eq_finset_gcd {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    ∃ u : ι → ℤ, ∑ i ∈ s, a i * u i = ((s.gcd (fun i ↦ (a i).natAbs) : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert j t hj ih =>
    obtain ⟨u₀, hu₀⟩ := ih
    let g : ℕ := t.gcd (fun i ↦ (a i).natAbs)
    let α : ℤ := Int.gcdA (a j) (g : ℤ)
    let β : ℤ := Int.gcdB (a j) (g : ℤ)
    refine ⟨fun i ↦ if i = j then α else u₀ i * β, ?_⟩
    rw [Finset.sum_insert hj]
    dsimp only
    rw [ite_eq_left rfl]
    have hsum :
        ∑ i ∈ t, a i * (if i = j then α else u₀ i * β) = (∑ i ∈ t, a i * u₀ i) * β := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      rw [ite_eq_right hij, mul_assoc]
    rw [hsum, hu₀, Finset.gcd_insert]
    have hgcd_eq :
        ((GCDMonoid.gcd (a j).natAbs g : ℕ) : ℤ) = (Int.gcd (a j) (g : ℤ) : ℤ) := by
      rw [gcd_eq_nat_gcd, Int.gcd_def, Int.natAbs_natCast]
    rw [hgcd_eq, Int.gcd_eq_gcd_ab (a j) (g : ℤ)]

/-- Multi-variable Bézout identity: every primitive integer vector $a \in \mathbb{Z}^d$ admits an
integer vector $u \in \mathbb{Z}^d$ with $\sum_i a_i u_i = 1$. -/
theorem IsPrimitiveIntVec.exists_dotProduct_eq_one {d : ℕ} {a : Fin d → ℤ}
    (ha : IsPrimitiveIntVec a) :
    ∃ u : Fin d → ℤ, ∑ i : Fin d, a i * u i = 1 := by
  obtain ⟨u, hu⟩ := exists_linear_comb_eq_finset_gcd Finset.univ a
  have hgcd : Finset.univ.gcd (fun i : Fin d ↦ (a i).natAbs) = 1 := ha
  rw [hgcd, Nat.cast_one] at hu
  exact ⟨u, hu⟩

/-! ### 2. Modular-Arithmetic Lattice Hyperplane Bound on $[n]^d$ -/

private lemma eq_of_proj_eq_of_dotProduct_eq {d : ℕ} {a : Fin d → ℤ} {i₀ : Fin d}
    (hai₀ : a i₀ ≠ 0) {x y : Fin d → ℤ} (hproj : ∀ i : Fin d, i ≠ i₀ → x i = y i)
    (hx : ∑ i : Fin d, a i * x i = 0) (hy : ∑ i : Fin d, a i * y i = 0) :
    x = y := by
  have hdiff : ∑ i : Fin d, a i * (x i - y i) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hx, hy, sub_self]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hdiff
  have herase : ∑ i ∈ Finset.univ.erase i₀, a i * (x i - y i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hproj i (Finset.ne_of_mem_erase hi), sub_self, mul_zero]
  rw [herase, add_zero, mul_eq_zero] at hdiff
  have hxi₀ : x i₀ = y i₀ := sub_eq_zero.mp (hdiff.resolve_left hai₀)
  ext i
  by_cases hi : i = i₀
  · exact hi ▸ hxi₀
  · exact hproj i hi

private lemma intCast_zmod_eq_zero_of_natAbs_eq {z : ℤ} {s : ℕ} (hz : z.natAbs = s) :
    (z : ZMod s) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  rcases Int.natAbs_eq z with h | h
  · exact ⟨1, by rw [h, hz, mul_one]⟩
  · exact ⟨-1, by rw [h, hz, mul_neg_one]⟩

private lemma card_subtype_ne_fin {d : ℕ} (i₀ : Fin d) :
    Fintype.card {i : Fin d // i ≠ i₀} = d - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

private lemma sum_zmod_compl_of_dotProduct_eq {d s : ℕ} {a x : Fin d → ℤ} {i₀ : Fin d}
    (hai₀ : (a i₀ : ZMod s) = 0) {c : ℤ} (hsum : ∑ i : Fin d, a i * x i = c) :
    ∑ i : {i : Fin d // i ≠ i₀}, (a i.1 : ZMod s) * (x i.1 : ZMod s) = (c : ZMod s) := by
  have hz : ((∑ i : Fin d, a i * x i : ℤ) : ZMod s) = (c : ZMod s) := congrArg Int.cast hsum
  push_cast at hz
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hai₀, zero_mul, zero_add] at hz
  have hsub :
      ∑ j ∈ Finset.univ.erase i₀, (a j : ZMod s) * (x j : ZMod s) =
        ∑ i : {i : Fin d // i ≠ i₀}, (a i.1 : ZMod s) * (x i.1 : ZMod s) :=
    Finset.sum_subtype (Finset.univ.erase i₀) (fun i ↦ by simp)
      (fun j ↦ (a j : ZMod s) * (x j : ZMod s))
  exact hsub.symm.trans hz

private lemma card_Icc_filter_zmod_le (n s : ℕ) (hs : 1 ≤ s) (r : ZMod s) :
    #((Finset.Icc (1 : ℤ) (n : ℤ)).filter fun z : ℤ ↦ (z : ZMod s) = r) ≤ n / s + 1 := by
  let S : Finset ℤ := (Finset.Icc (1 : ℤ) (n : ℤ)).filter fun z : ℤ ↦ (z : ZMod s) = r
  let q : ℤ → ℕ := fun z ↦ (z - 1).toNat / s
  have hmaps : Set.MapsTo q S (Finset.range (n / s + 1)) := by
    intro z hz
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hz
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : (z - 1).toNat ≤ n))
  have hinj : Set.InjOn q S := by
    intro z₁ hz₁ z₂ hz₂ hq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hz₁ hz₂
    let m₁ : ℕ := (z₁ - 1).toNat
    let m₂ : ℕ := (z₂ - 1).toNat
    have hz₁_eq : z₁ = (m₁ : ℤ) + 1 := by omega
    have hz₂_eq : z₂ = (m₂ : ℤ) + 1 := by omega
    have hm₁_mod : m₁ % s < s := Nat.mod_lt m₁ (by omega)
    have hm₂_mod : m₂ % s < s := Nat.mod_lt m₂ (by omega)
    have hdiff_eq : z₁ - z₂ = ((m₁ % s : ℕ) : ℤ) - ((m₂ % s : ℕ) : ℤ) := by
      have hd₁ : s * (m₁ / s) + m₁ % s = m₁ := Nat.div_add_mod m₁ s
      have hd₂ : s * (m₂ / s) + m₂ % s = m₂ := Nat.div_add_mod m₂ s
      have hmul : s * (m₁ / s) = s * (m₂ / s) := congrArg (s * ·) hq
      omega
    have habs_lt : (z₁ - z₂).natAbs < s := by omega
    have hmod_zero : ((z₁ - z₂ : ℤ) : ZMod s) = 0 := by rw [Int.cast_sub, hz₁.2, hz₂.2, sub_self]
    have hdvdZ : (s : ℤ) ∣ z₁ - z₂ :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (z₁ - z₂) s).mp hmod_zero
    have hzero : (z₁ - z₂).natAbs = 0 :=
      Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd_left.mp hdvdZ) habs_lt
    omega
  calc
    #S ≤ #(Finset.range (n / s + 1)) := Finset.card_le_card_of_injOn q hmaps hinj
    _ = n / s + 1 := Finset.card_range _

/-- For $d \ge 2$ and any primitive integer vector $a \in \mathbb{Z}^d$ with
$s = \|a\|_\infty \le n$, the number of points $x \in \{1, \dots, n\}^d$ satisfying
$\sum_i a_i x_i = 0$ is at most $3^d n^{d - 1} / s$. -/
theorem card_intHyperplaneCube_le {d n : ℕ} (hd : 2 ≤ d) {a : Fin d → ℤ}
    (ha : IsPrimitiveIntVec a) (hn : intSupNorm a ≤ n) :
    (#(intHyperplaneCube d n a) : ℝ) ≤
      (3 : ℝ) ^ d * (n : ℝ) ^ (d - 1) / (intSupNorm a : ℝ) := by
  let s : ℕ := intSupNorm a
  have hs_pos : 1 ≤ s := ha.intSupNorm_pos
  have : NeZero s := ⟨by omega⟩
  obtain ⟨i₀, hai₀_abs⟩ := exists_natAbs_eq_intSupNorm (by omega : 1 ≤ d) a
  have hai₀_ne : a i₀ ≠ 0 := fun h0 ↦ by rw [h0, Int.natAbs_zero] at hai₀_abs; omega
  have hai₀_mod : (a i₀ : ZMod s) = 0 := intCast_zmod_eq_zero_of_natAbs_eq hai₀_abs
  let Idx := {i : Fin d // i ≠ i₀}
  have hcard_Idx : Fintype.card Idx = d - 1 := card_subtype_ne_fin i₀
  let φ : (Idx → ZMod s) → ZMod s := fun y ↦ ∑ i : Idx, (a i.1 : ZMod s) * y i
  let K : Finset (Idx → ZMod s) := Finset.univ.filter fun y ↦ φ y = 0
  obtain ⟨u, hu⟩ := ha.exists_dotProduct_eq_one
  let u' : Idx → ZMod s := fun i ↦ (u i.1 : ZMod s)
  have hφ_u' : φ u' = 1 := by simpa [φ, u'] using sum_zmod_compl_of_dotProduct_eq hai₀_mod hu
  have hφ_shift : ∀ (y : Idx → ZMod s) (r : ZMod s),
      φ (fun i ↦ y i + r * u' i) = φ y + r := by
    intro y r
    have hlin : φ (fun i ↦ y i + r * u' i) = φ y + r * φ u' := by
      simp only [φ, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlin, hφ_u', mul_one]
  have hK_mul : #K * s = s ^ (d - 1) := by
    have hbij :
        #(K ×ˢ (Finset.univ : Finset (ZMod s))) = #(Finset.univ : Finset (Idx → ZMod s)) := by
      refine Finset.card_bij'
        (fun p _ ↦ fun i ↦ p.1 i + p.2 * u' i)
        (fun z _ ↦ (fun i ↦ z i - φ z * u' i, φ z))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun z _ ↦ ?_) (fun p hp ↦ ?_) (fun z _ ↦ ?_)
      · rw [Finset.mem_product]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
        have hsub : (fun i : Idx ↦ z i - φ z * u' i) = fun i ↦ z i + (-φ z) * u' i := by
          ext i; ring
        rw [hsub, hφ_shift, add_neg_cancel]
      · have hpK : φ p.1 = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        have hφ_eq : φ (fun i ↦ p.1 i + p.2 * u' i) = p.2 := by rw [hφ_shift, hpK, zero_add]
        ext i
        · dsimp; rw [hφ_eq, add_sub_cancel_right]
        · exact hφ_eq
      · ext i; dsimp; exact sub_add_cancel (z i) (φ z * u' i)
    rw [Finset.card_product, Finset.card_univ, ZMod.card, Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, hcard_Idx, ZMod.card] at hbij
    exact hbij
  have hK_card : #K = s ^ (d - 2) := by
    have hexp : s ^ (d - 1) = s ^ (d - 2) * s := by rw [← pow_succ]; congr 1; omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < s) (hK_mul.trans hexp)
  let resSlice : ZMod s → Finset ℤ :=
    fun r ↦ (Finset.Icc (1 : ℤ) (n : ℤ)).filter fun z : ℤ ↦ (z : ZMod s) = r
  let boxOf : (Idx → ZMod s) → Finset (Idx → ℤ) :=
    fun y ↦ Fintype.piFinset fun i : Idx ↦ resSlice (y i)
  let π : (Fin d → ℤ) → (Idx → ℤ) := fun x i ↦ x i.1
  have hπ_maps : Set.MapsTo π (intHyperplaneCube d n a) (K.biUnion boxOf) := by
    intro x hx
    rw [Finset.mem_coe, mem_intHyperplaneCube] at hx
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨fun i ↦ (x i.1 : ZMod s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa [φ] using sum_zmod_compl_of_dotProduct_eq hai₀_mod hx.2
    · rw [Fintype.mem_piFinset]
      exact fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (mem_intGridCube.mp hx.1 i.1), rfl⟩
  have hπ_inj : Set.InjOn π (intHyperplaneCube d n a) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, mem_intHyperplaneCube] at hx hy
    exact eq_of_proj_eq_of_dotProduct_eq hai₀_ne (fun i hi ↦ congr_fun hxy ⟨i, hi⟩) hx.2 hy.2
  have hnat_bound : #(intHyperplaneCube d n a) ≤ s ^ (d - 2) * (n / s + 1) ^ (d - 1) := by
    calc
      #(intHyperplaneCube d n a) ≤ #(K.biUnion boxOf) :=
        Finset.card_le_card_of_injOn π hπ_maps hπ_inj
      _ ≤ ∑ y ∈ K, #(boxOf y) := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ K, (n / s + 1) ^ (d - 1) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [Fintype.card_piFinset]
        calc
          ∏ i : Idx, #(resSlice (y i)) ≤ ∏ _ : Idx, (n / s + 1) :=
            Finset.prod_le_prod fun i _ ↦ card_Icc_filter_zmod_le n s hs_pos (y i)
          _ = (n / s + 1) ^ (d - 1) := by rw [Finset.prod_const, Finset.card_univ, hcard_Idx]
      _ = s ^ (d - 2) * (n / s + 1) ^ (d - 1) := by rw [Finset.sum_const, hK_card, smul_eq_mul]
  have hs_real_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hquot_le : ((n / s + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (s : ℝ) := by
    have hdiv_le : ((n / s : ℕ) : ℝ) ≤ (n : ℝ) / (s : ℝ) := by
      rw [le_div_iff₀ hs_real_pos]
      exact_mod_cast Nat.div_mul_le_self n s
    have hone_le : (1 : ℝ) ≤ (n : ℝ) / (s : ℝ) := by
      rw [one_le_div hs_real_pos]
      exact_mod_cast hn
    rw [mul_div_assoc]
    push_cast
    linarith
  calc
    (#(intHyperplaneCube d n a) : ℝ) ≤
        ((s ^ (d - 2) * (n / s + 1) ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hnat_bound
    _ = (s : ℝ) ^ (d - 2) * ((n / s + 1 : ℕ) : ℝ) ^ (d - 1) := by push_cast; rfl
    _ ≤ (s : ℝ) ^ (d - 2) * (2 * (n : ℝ) / (s : ℝ)) ^ (d - 1) := by gcongr
    _ = (2 : ℝ) ^ (d - 1) * (n : ℝ) ^ (d - 1) / (s : ℝ) := by
      have hexp : (s : ℝ) ^ (d - 1) = (s : ℝ) ^ (d - 2) * (s : ℝ) := by
        rw [← pow_succ]; congr 1; omega
      rw [div_pow, mul_pow, hexp, ← mul_div_assoc]
      have hs_ne : (s : ℝ) ≠ 0 := hs_real_pos.ne'
      have hspow_ne : (s : ℝ) ^ (d - 2) ≠ 0 := pow_ne_zero _ hs_ne
      field_simp [hs_ne, hspow_ne]
    _ ≤ (3 : ℝ) ^ d * (n : ℝ) ^ (d - 1) / (s : ℝ) := by
      have hpow : (2 : ℝ) ^ (d - 1) ≤ (3 : ℝ) ^ d :=
        (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 3) _).trans
          (pow_le_pow_right₀ (by norm_num) (by omega))
      gcongr

/-- Euclidean-space formulation of the lattice hyperplane bound: for $d \ge 2$ and any primitive
integer normal $a \in \mathbb{Z}^d$ with $\|a\|_\infty \le n$, at most
$3^d n^{d - 1} / \|a\|_\infty$ points of `latticeCube d n` satisfy $\sum_i a_i p_i = 0$. -/
theorem card_latticeCube_inter_intHyperplane_le {d n : ℕ} (hd : 2 ≤ d) {a : Fin d → ℤ}
    (ha : IsPrimitiveIntVec a) (hn : intSupNorm a ≤ n) :
    (#((latticeCube d n).filter fun p ↦ ∑ i : Fin d, (a i : ℝ) * p.ofLp i = 0) : ℝ) ≤
      (3 : ℝ) ^ d * (n : ℝ) ^ (d - 1) / (intSupNorm a : ℝ) := by
  have heq :
      ((latticeCube d n).filter fun p ↦ ∑ i : Fin d, (a i : ℝ) * p.ofLp i = 0) =
        (intHyperplaneCube d n a).map (intToEuclidean d) := by
    rw [latticeCube_def, Finset.filter_map]
    congr 1
    ext x
    simp only [Finset.mem_filter, Function.comp_apply, intToEuclidean_ofLp, mem_intHyperplaneCube]
    refine and_congr_right fun _ ↦ ?_
    have hcast : ∑ i : Fin d, (a i : ℝ) * (x i : ℝ) = ((∑ i : Fin d, a i * x i : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast, Int.cast_eq_zero]
  rw [heq, Finset.card_map]
  exact card_intHyperplaneCube_le hd ha hn

/-! ### 3. Centered Integer Box Hyperplane Bound for Arbitrary $\|a\|_\infty \ge 1$ -/

/-- The centered symmetric integer box $\{-n, \dots, n\}^d$ in `Fin d → ℤ`. -/
def intSymmBox (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)

/-- Definitional unfolding of `intSymmBox`. -/
theorem intSymmBox_def (d n : ℕ) :
    intSymmBox d n = Fintype.piFinset fun _ ↦ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
  rfl

/-- Membership characterization for `intSymmBox`. -/
@[simp, grind =]
theorem mem_intSymmBox {d n : ℕ} {x : Fin d → ℤ} :
    x ∈ intSymmBox d n ↔ ∀ i : Fin d, -(n : ℤ) ≤ x i ∧ x i ≤ (n : ℤ) := by
  simp [intSymmBox]

/-- The cardinality of `intSymmBox d n` is $(2 n + 1)^d$. -/
@[simp]
theorem card_intSymmBox (d n : ℕ) : #(intSymmBox d n) = (2 * n + 1) ^ d := by
  rw [intSymmBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  congr 1
  omega

/-- The zero vector belongs to `intSymmBox d n`. -/
theorem zero_mem_intSymmBox (d n : ℕ) : (0 : Fin d → ℤ) ∈ intSymmBox d n := by
  simp

/-- The intersection of `intSymmBox d n` with the homogeneous hyperplane
$\sum_{i=1}^d a_i x_i = 0$. -/
def intSymmHyperplane (d n : ℕ) (a : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (intSymmBox d n).filter fun x ↦ ∑ i : Fin d, a i * x i = 0

/-- Definitional unfolding of `intSymmHyperplane`. -/
theorem intSymmHyperplane_def (d n : ℕ) (a : Fin d → ℤ) :
    intSymmHyperplane d n a =
      (intSymmBox d n).filter fun x ↦ ∑ i : Fin d, a i * x i = 0 := by
  rfl

/-- Membership characterization for `intSymmHyperplane`. -/
@[simp, grind =]
theorem mem_intSymmHyperplane {d n : ℕ} {a x : Fin d → ℤ} :
    x ∈ intSymmHyperplane d n a ↔
      x ∈ intSymmBox d n ∧ ∑ i : Fin d, a i * x i = 0 := by
  simp [intSymmHyperplane]

/-- The zero vector always belongs to `intSymmHyperplane d n a`. -/
theorem zero_mem_intSymmHyperplane (d n : ℕ) (a : Fin d → ℤ) :
    (0 : Fin d → ℤ) ∈ intSymmHyperplane d n a := by
  rw [mem_intSymmHyperplane]
  exact ⟨zero_mem_intSymmBox d n, by simp⟩

private lemma finrank_span_intSymmHyperplane_le {d : ℕ} (n : ℕ) {a : Fin d → ℤ} (ha : a ≠ 0) :
    Module.finrank ℝ
      (Submodule.span ℝ
        (((intSymmHyperplane d n a).map (intToEuclidean d)) :
          Set (EuclideanSpace ℝ (Fin d)))) ≤ d - 1 := by
  let a_R : EuclideanSpace ℝ (Fin d) := intToEuclidean d a
  have ha_R_ne : a_R ≠ 0 := by
    intro h0
    rw [← intToEuclidean_zero d] at h0
    exact ha (intToEuclidean_injective d h0)
  let W_S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ
      (((intSymmHyperplane d n a).map (intToEuclidean d)) : Set (EuclideanSpace ℝ (Fin d)))
  have hW_orth : W_S ≤ (Submodule.span ℝ ({a_R} : Set (EuclideanSpace ℝ (Fin d))))ᗮ := by
    rw [Submodule.span_le]
    intro p hp
    rw [Finset.mem_coe, Finset.mem_map] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp only [a_R, PiLp.inner_apply, intToEuclidean_ofLp, RCLike.inner_apply, conj_trivial]
    have hx0 := (mem_intSymmHyperplane.mp hx).2
    have hcast0 : ∑ i : Fin d, (a i : ℝ) * (x i : ℝ) = 0 := by exact_mod_cast hx0
    simpa only [mul_comm] using hcast0
  have horth_fr :
      Module.finrank ℝ (Submodule.span ℝ ({a_R} : Set (EuclideanSpace ℝ (Fin d))))ᗮ = d - 1 := by
    have hsum :=
      Submodule.finrank_add_finrank_orthogonal
        (Submodule.span ℝ ({a_R} : Set (EuclideanSpace ℝ (Fin d))))
    rw [finrank_span_singleton ha_R_ne, finrank_euclideanSpace_fin] at hsum
    omega
  exact (Submodule.finrank_mono hW_orth).trans_eq horth_fr

/-- Natural-number spanning bound on `intSymmHyperplane d n a`: whenever $d \ge 2$, $n \ge 1$,
$a \in \mathbb{Z}^d$ is primitive, and `intSymmHyperplane d n a` spans a $(d - 1)$-dimensional
real subspace of `EuclideanSpace ℝ (Fin d)`, we have
`#(intSymmHyperplane d n a) * intSupNorm a ≤ ((2 * d + 1) * n) ^ (d - 1)`. -/
theorem nat_card_intSymmHyperplane_mul_intSupNorm_le {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {a : Fin d → ℤ} (ha : IsPrimitiveIntVec a)
    (hspan : Module.finrank ℝ
      (Submodule.span ℝ
        (((intSymmHyperplane d n a).map (intToEuclidean d)) :
          Set (EuclideanSpace ℝ (Fin d)))) = d - 1) :
    #(intSymmHyperplane d n a) * intSupNorm a ≤ ((2 * d + 1) * n) ^ (d - 1) := by
  classical
  let s : ℕ := intSupNorm a
  have hs_pos : 1 ≤ s := ha.intSupNorm_pos
  have : NeZero s := ⟨by omega⟩
  obtain ⟨i₀, hai₀_abs⟩ := exists_natAbs_eq_intSupNorm (by omega : 1 ≤ d) a
  have hai₀_ne : a i₀ ≠ 0 := fun h0 ↦ by rw [h0, Int.natAbs_zero] at hai₀_abs; omega
  have hai₀_mod : (a i₀ : ZMod s) = 0 := intCast_zmod_eq_zero_of_natAbs_eq hai₀_abs
  let Idx := {i : Fin d // i ≠ i₀}
  have hcard_Idx : Fintype.card Idx = d - 1 := card_subtype_ne_fin i₀
  let S : Finset (Fin d → ℤ) := intSymmHyperplane d n a
  let π : (Fin d → ℤ) → (Idx → ℤ) := fun x i ↦ x i.1
  have hπ_inj : Set.InjOn π S := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, mem_intSymmHyperplane] at hx hy
    exact eq_of_proj_eq_of_dotProduct_eq hai₀_ne (fun i hi ↦ congr_fun hxy ⟨i, hi⟩) hx.2 hy.2
  let S' : Finset (Idx → ℤ) := S.image π
  have hS'_card : #S' = #S := Finset.card_image_of_injOn hπ_inj
  have hS'_mod : ∀ y ∈ S', ∑ j : Idx, (a j.1 : ZMod s) * (y j : ZMod s) = 0 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simpa [π] using sum_zmod_compl_of_dotProduct_eq hai₀_mod (mem_intSymmHyperplane.mp hx).2
  have hS'_box : ∀ y ∈ S', ∀ j : Idx, -(n : ℤ) ≤ y j ∧ y j ≤ (n : ℤ) := by
    intro y hy j
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact mem_intSymmBox.mp (mem_intSymmHyperplane.mp hx).1 j.1
  let castIdx : (Idx → ℤ) → (Idx → ℝ) := fun y j ↦ (y j : ℝ)
  have htop : ⊤ ≤ Submodule.span ℝ (castIdx '' (S' : Set (Idx → ℤ))) := by
    let P_lin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Idx → ℝ) :=
      { toFun := fun p j ↦ p.ofLp j.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let L_a : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
      { toFun := fun p ↦ ∑ i : Fin d, (a i : ℝ) * (EuclideanSpace.equiv (Fin d) ℝ p i)
        map_add' := fun p q ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c p ↦ by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring }
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ ((S.map (intToEuclidean d)) : Set (EuclideanSpace ℝ (Fin d)))
    have hW_le : W ≤ LinearMap.ker L_a := by
      rw [Submodule.span_le]; intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
      rw [SetLike.mem_coe, LinearMap.mem_ker,
        show L_a (intToEuclidean d x) = ∑ i : Fin d, (a i : ℝ) * (x i : ℝ) by simp [L_a]]
      exact_mod_cast (mem_intSymmHyperplane.mp hx).2
    have hPW_inj : Function.Injective (P_lin.comp W.subtype) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
      rw [LinearMap.mem_ker] at hw
      have hL : ∑ i : Fin d, (a i : ℝ) * w.1.ofLp i = 0 := hW_le w.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hL
      have herase : ∑ i ∈ Finset.univ.erase i₀, (a i : ℝ) * w.1.ofLp i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hwi : w.1.ofLp i = 0 := congr_fun hw ⟨i, Finset.ne_of_mem_erase hi⟩
          rw [hwi, mul_zero]
      rw [herase, add_zero, mul_eq_zero] at hL
      have hwi₀ : w.1.ofLp i₀ = 0 := hL.resolve_left (by exact_mod_cast hai₀_ne)
      apply Subtype.ext; ext i
      by_cases hi : i = i₀
      · exact hi ▸ hwi₀
      · exact congr_fun hw ⟨i, hi⟩
    have himg :
        P_lin '' ((S.map (intToEuclidean d)) : Set (EuclideanSpace ℝ (Fin d))) =
          castIdx '' (S' : Set (Idx → ℤ)) := by
      ext v
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map, S', Finset.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨π x, ⟨x, hx, rfl⟩, funext fun j ↦ (intToEuclidean_ofLp d x j.1).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨intToEuclidean d x, ⟨x, hx, rfl⟩, funext fun j ↦ intToEuclidean_ofLp d x j.1⟩
    have hrange_eq :
        LinearMap.range (P_lin.comp W.subtype) =
          Submodule.span ℝ (castIdx '' (S' : Set (Idx → ℤ))) := by
      rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_span, himg]
    have hfinrank_span :
        Module.finrank ℝ (Submodule.span ℝ (castIdx '' (S' : Set (Idx → ℤ)))) = d - 1 := by
      rw [← hrange_eq, LinearMap.finrank_range_of_inj hPW_inj, hspan]
    exact (Submodule.eq_top_of_finrank_eq
      (by rw [Module.finrank_pi, hcard_Idx, hfinrank_span])).ge
  let b₀ := Module.Basis.ofSpan (K := ℝ) (V := Idx → ℝ) htop
  let BIdx := (LinearIndepOn.extend (linearIndepOn_empty ℝ id)
    (Set.empty_subset (castIdx '' (S' : Set (Idx → ℤ)))))
  let _ : Fintype BIdx := Fintype.ofFinite BIdx
  have hb₀_card : Fintype.card BIdx = d - 1 := by
    have hfr := Module.finrank_eq_card_basis b₀
    rw [Module.finrank_pi, hcard_Idx] at hfr; exact hfr.symm
  have hb₀_mem : ∀ r : BIdx, ∃ y ∈ S', castIdx y = b₀ r :=
    fun r ↦ Module.Basis.ofSpan_subset htop (Set.mem_range_self r)
  let v : BIdx → (Idx → ℤ) := fun r ↦ (hb₀_mem r).choose
  have hv_mem : ∀ r : BIdx, v r ∈ S' := fun r ↦ (hb₀_mem r).choose_spec.1
  have hv_cast : ∀ r : BIdx, castIdx (v r) = b₀ r := fun r ↦ (hb₀_mem r).choose_spec.2
  obtain ⟨u₀, hu₀⟩ := ha.exists_dotProduct_eq_one
  let u : Idx → ℤ := fun j ↦ u₀ j.1
  have hu_mod : ∑ j : Idx, (a j.1 : ZMod s) * (u j : ZMod s) = 1 := by
    simpa [u] using sum_zmod_compl_of_dotProduct_eq hai₀_mod hu₀
  let α : Fin s → BIdx → ℝ := fun k r ↦ b₀.repr (fun j : Idx ↦ (k.1 : ℝ) * (u j : ℝ)) r
  let w : Fin s → (Idx → ℤ) := fun k j ↦ (k.1 : ℤ) * u j - ∑ r : BIdx, ⌊α k r⌋ * v r j
  have hw_mod : ∀ k : Fin s, ∑ j : Idx, (a j.1 : ZMod s) * (w k j : ZMod s) = (k.1 : ZMod s) := by
    intro k
    have hterm :
        ∑ j : Idx, (a j.1 : ZMod s) * (w k j : ZMod s) =
          (k.1 : ZMod s) * (∑ j : Idx, (a j.1 : ZMod s) * (u j : ZMod s)) -
            ∑ r : BIdx, (⌊α k r⌋ : ZMod s) * (∑ j : Idx, (a j.1 : ZMod s) * (v r j : ZMod s)) := by
      simp only [w, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum, mul_sub,
        Finset.sum_sub_distrib, Finset.mul_sum]
      refine congrArg₂ Sub.sub (Finset.sum_congr rfl fun j _ ↦ by ring) ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hterm, hu_mod, mul_one]
    have hv_zero :
        ∑ r : BIdx, (⌊α k r⌋ : ZMod s) *
          (∑ j : Idx, (a j.1 : ZMod s) * (v r j : ZMod s)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [hS'_mod (v r) (hv_mem r), mul_zero]
    rw [hv_zero, sub_zero]
  have hw_bound : ∀ (k : Fin s) (j : Idx),
      -((d - 1 : ℤ) * (n : ℤ)) ≤ w k j ∧ w k j ≤ (d - 1 : ℤ) * (n : ℤ) := by
    intro k j
    have hrepr : ∑ r : BIdx, α k r * (v r j : ℝ) = (k.1 : ℝ) * (u j : ℝ) := by
      have hsum := congr_fun (b₀.sum_repr (fun j' : Idx ↦ (k.1 : ℝ) * (u j' : ℝ))) j
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hv_cast, castIdx] using hsum
    have hfract : (w k j : ℝ) = ∑ r : BIdx, Int.fract (α k r) * (v r j : ℝ) := by
      simp only [w, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum, ← hrepr,
        ← Finset.sum_sub_distrib, Int.fract]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have habs : |(w k j : ℝ)| ≤ ((d - 1 : ℕ) : ℝ) * (n : ℝ) := by
      rw [hfract]
      calc
        |∑ r : BIdx, Int.fract (α k r) * (v r j : ℝ)| ≤
            ∑ r : BIdx, |Int.fract (α k r) * (v r j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : BIdx, (n : ℝ) := Finset.sum_le_sum fun r _ ↦ by
          rw [abs_mul, abs_of_nonneg (Int.fract_nonneg (α k r))]
          have hvb := hS'_box (v r) (hv_mem r) j
          have hv_le : |(v r j : ℝ)| ≤ (n : ℝ) :=
            abs_le.mpr ⟨by exact_mod_cast hvb.1, by exact_mod_cast hvb.2⟩
          exact (mul_le_mul (Int.fract_lt_one (α k r)).le hv_le (abs_nonneg _)
            zero_le_one).trans_eq (one_mul _)
        _ = ((d - 1 : ℕ) : ℝ) * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, hb₀_card, nsmul_eq_mul]
    have hd1 : ((d - 1 : ℕ) : ℝ) * (n : ℝ) = (((d - 1 : ℤ) * (n : ℤ) : ℤ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; push_cast; rfl
    rw [hd1, ← Int.cast_abs] at habs
    exact abs_le.mp (Int.cast_le.mp habs)
  let bigBox : Finset (Idx → ℤ) :=
    Fintype.piFinset fun _ : Idx ↦ Finset.Icc (-(d : ℤ) * (n : ℤ)) ((d : ℤ) * (n : ℤ))
  let P_prod : Finset ((Idx → ℤ) × Fin s) := S' ×ˢ (Finset.univ : Finset (Fin s))
  let Φ : (Idx → ℤ) × Fin s → (Idx → ℤ) := fun p j ↦ p.1 j + w p.2 j
  have hΦ_maps : Set.MapsTo Φ P_prod bigBox := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_product] at hp
    rw [Finset.mem_coe, Fintype.mem_piFinset]; intro j
    have hy := hS'_box p.1 hp.1 j; have hw := hw_bound p.2 j
    exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
  have hΦ_inj : Set.InjOn Φ P_prod := by
    intro p₁ hp₁ p₂ hp₂ hEq
    rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    have hmod_Φ : ∀ p : (Idx → ℤ) × Fin s, p.1 ∈ S' →
        ∑ j : Idx, (a j.1 : ZMod s) * (Φ p j : ZMod s) = (p.2.1 : ZMod s) := fun p hpS' ↦ by
      simp only [Φ, Int.cast_add, mul_add, Finset.sum_add_distrib]
      rw [hS'_mod p.1 hpS', hw_mod p.2, zero_add]
    have hk_mod : (p₁.2.1 : ZMod s) = (p₂.2.1 : ZMod s) := by
      rw [← hmod_Φ p₁ hp₁.1, ← hmod_Φ p₂ hp₂.1, hEq]
    have hk_eq : p₁.2 = p₂.2 := Fin.ext <| by
      rw [← ZMod.val_natCast_of_lt p₁.2.2, ← ZMod.val_natCast_of_lt p₂.2.2, hk_mod]
    refine Prod.ext (funext fun j ↦ ?_) hk_eq
    have hj := congr_fun hEq j; simp only [Φ, hk_eq] at hj; linarith
  have hcard_prod : #P_prod ≤ #bigBox := Finset.card_le_card_of_injOn Φ hΦ_maps hΦ_inj
  rw [Finset.card_product, hS'_card, Finset.card_univ, Fintype.card_fin] at hcard_prod
  have hbigBox_card : #bigBox = (2 * d * n + 1) ^ (d - 1) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcard_Idx, Int.card_Icc]
    have hlen : (d : ℤ) * (n : ℤ) + 1 - -(d : ℤ) * (n : ℤ) = ((2 * d * n + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [hlen, Int.toNat_natCast]
  rw [hbigBox_card] at hcard_prod
  exact hcard_prod.trans (Nat.pow_le_pow_left (by nlinarith) (d - 1))

/-- Real-valued spanning bound on `intSymmHyperplane d n a` for primitive $a \in \mathbb{Z}^d$. -/
theorem card_intSymmHyperplane_mul_intSupNorm_le {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {a : Fin d → ℤ} (ha : IsPrimitiveIntVec a)
    (hspan : Module.finrank ℝ
      (Submodule.span ℝ
        (((intSymmHyperplane d n a).map (intToEuclidean d)) :
          Set (EuclideanSpace ℝ (Fin d)))) = d - 1) :
    (#(intSymmHyperplane d n a) : ℝ) * (intSupNorm a : ℝ) ≤
      ((2 * (d : ℝ) + 1) * (n : ℝ)) ^ (d - 1) := by
  have hnat := nat_card_intSymmHyperplane_mul_intSupNorm_le hd hn ha hspan
  have hcast :
      ((#(intSymmHyperplane d n a) * intSupNorm a : ℕ) : ℝ) ≤
        ((((2 * d + 1) * n) ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hcast

/-- If `intSymmHyperplane d n a` spans a $(d - 1)$-dimensional subspace for a primitive vector $a$,
then `intSupNorm a ≤ ((2 * d + 1) * n) ^ (d - 1)`. -/
theorem intSupNorm_le_of_finrank_intSymmHyperplane {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {a : Fin d → ℤ} (ha : IsPrimitiveIntVec a)
    (hspan : Module.finrank ℝ
      (Submodule.span ℝ
        (((intSymmHyperplane d n a).map (intToEuclidean d)) :
          Set (EuclideanSpace ℝ (Fin d)))) = d - 1) :
    intSupNorm a ≤ ((2 * d + 1) * n) ^ (d - 1) := by
  have hpos : 1 ≤ #(intSymmHyperplane d n a) :=
    Finset.card_pos.mpr ⟨0, zero_mem_intSymmHyperplane d n a⟩
  calc
    intSupNorm a = 1 * intSupNorm a := (one_mul _).symm
    _ ≤ #(intSymmHyperplane d n a) * intSupNorm a := Nat.mul_le_mul_right _ hpos
    _ ≤ ((2 * d + 1) * n) ^ (d - 1) :=
      nat_card_intSymmHyperplane_mul_intSupNorm_le hd hn ha hspan

/-- Divided real form of the centered box hyperplane bound:
`#(intSymmHyperplane d n a) ≤ (2 * d + 1) ^ (d - 1) * n ^ (d - 1) / intSupNorm a`. -/
theorem card_intSymmHyperplane_le {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {a : Fin d → ℤ} (ha : IsPrimitiveIntVec a)
    (hspan : Module.finrank ℝ
      (Submodule.span ℝ
        (((intSymmHyperplane d n a).map (intToEuclidean d)) :
          Set (EuclideanSpace ℝ (Fin d)))) = d - 1) :
    (#(intSymmHyperplane d n a) : ℝ) ≤
      (2 * (d : ℝ) + 1) ^ (d - 1) * (n : ℝ) ^ (d - 1) / (intSupNorm a : ℝ) := by
  have hs_pos : (0 : ℝ) < (intSupNorm a : ℝ) := by exact_mod_cast ha.intSupNorm_pos
  rw [le_div_iff₀ hs_pos, ← mul_pow]
  exact card_intSymmHyperplane_mul_intSupNorm_le hd hn ha hspan

/-! ### 4. Rational Subspace Completion, Normal Counting, and Co-Hyperplanar $(d + 2)$-Subsets -/

private lemma exists_primitive_intVec_of_ratVec {d : ℕ} {q : Fin d → ℚ} (hq : q ≠ 0) :
    ∃ a : Fin d → ℤ, IsPrimitiveIntVec a ∧
      ∀ x : Fin d → ℤ, ∑ i : Fin d, a i * x i = 0 ↔ ∑ i : Fin d, q i * (x i : ℚ) = 0 := by
  let L : ℕ := ∏ k : Fin d, (q k).den
  have hL_pos : 0 < L := Finset.prod_pos fun k _ ↦ (q k).den_pos
  let c : Fin d → ℤ := fun i ↦ (q i).num * ↑(∏ k ∈ Finset.univ.erase i, (q k).den)
  have hc_cast : ∀ i : Fin d, (c i : ℚ) = (L : ℚ) * q i := by
    intro i
    have hL_eq : (∏ k ∈ Finset.univ.erase i, (q k).den) * (q i).den = L :=
      Finset.prod_erase_mul Finset.univ (fun k : Fin d ↦ (q k).den) (Finset.mem_univ i)
    have hden_ne : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_ne_zero
    have hnum : ((q i).num : ℚ) = q i * ((q i).den : ℚ) := by
      have hdiv := (q i).num_div_den
      exact (div_mul_cancel₀ ((q i).num : ℚ) hden_ne).symm.trans
        (congrArg (fun x : ℚ ↦ x * ((q i).den : ℚ)) hdiv)
    simp only [c, Int.cast_mul, Int.cast_natCast, hnum, ← hL_eq, Nat.cast_mul]
    ring
  have hc_ne : ∃ i : Fin d, i ∈ (Finset.univ : Finset (Fin d)) ∧ (c i).natAbs ≠ 0 := by
    have hq_ex : ∃ i : Fin d, q i ≠ 0 := by by_contra! hall; exact hq (funext hall)
    obtain ⟨i, hqi⟩ := hq_ex
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [ne_eq, Int.natAbs_eq_zero]
    intro hci
    have h0 : (c i : ℚ) = 0 := by exact_mod_cast hci
    rw [hc_cast, mul_eq_zero] at h0
    exact hqi (h0.resolve_left (Nat.cast_ne_zero.mpr hL_pos.ne'))
  let g : ℕ := Finset.univ.gcd (fun i : Fin d ↦ (c i).natAbs)
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr hc_ne)
  let a : Fin d → ℤ := fun i ↦ c i / (g : ℤ)
  have hca : ∀ i : Fin d, c i = (g : ℤ) * a i := by
    intro i
    have hdvdN : g ∣ (c i).natAbs :=
      Finset.gcd_dvd (f := fun j : Fin d ↦ (c j).natAbs) (Finset.mem_univ i)
    exact (Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr hdvdN)).symm
  have hprim : IsPrimitiveIntVec a := by
    rw [isPrimitiveIntVec_iff]
    refine Finset.extract_gcd' (fun i : Fin d ↦ (c i).natAbs) (fun i : Fin d ↦ (a i).natAbs)
      hc_ne fun i _ ↦ ?_
    calc
      (c i).natAbs = ((g : ℤ) * a i).natAbs := congrArg Int.natAbs (hca i)
      _ = g * (a i).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
  refine ⟨a, hprim, fun x ↦ ?_⟩
  have hrel :
      (g : ℚ) * (∑ i : Fin d, (a i : ℚ) * (x i : ℚ)) =
        (L : ℚ) * (∑ i : Fin d, q i * (x i : ℚ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hciQ : (g : ℚ) * (a i : ℚ) = (L : ℚ) * q i := by
      have h := congrArg (Int.cast (R := ℚ)) (hca i)
      push_cast at h
      exact h.symm.trans (hc_cast i)
    calc
      (g : ℚ) * ((a i : ℚ) * (x i : ℚ)) = ((g : ℚ) * (a i : ℚ)) * (x i : ℚ) := by ring
      _ = ((L : ℚ) * q i) * (x i : ℚ) := by rw [hciQ]
      _ = (L : ℚ) * (q i * (x i : ℚ)) := by ring
  have hgQ_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hLQ_ne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  have hsumQ : ∑ i : Fin d, (a i : ℚ) * (x i : ℚ) = ((∑ i : Fin d, a i * x i : ℤ) : ℚ) := by
    push_cast; rfl
  rw [← Int.cast_eq_zero (α := ℚ), ← hsumQ]
  constructor
  · intro h0
    rw [h0, mul_zero, eq_comm, mul_eq_zero] at hrel
    exact hrel.resolve_left hLQ_ne
  · intro h0
    rw [h0, mul_zero, mul_eq_zero] at hrel
    exact hrel.resolve_left hgQ_ne

private lemma linearIndependent_intToEuclidean_of_rat {d : ℕ} {ι : Type*} {z : ι → Fin d → ℤ}
    (hz : LinearIndependent ℚ (fun idx i ↦ (z idx i : ℚ))) :
    LinearIndependent ℝ (fun idx ↦ intToEuclidean d (z idx)) := by
  have hR : LinearIndependent ℝ (fun idx ↦ algebraMap ℚ ℝ ∘ (fun i : Fin d ↦ (z idx i : ℚ))) :=
    (linearIndependent_algebraMap_comp_iff (R := ℚ) (S := ℝ)).mpr hz
  have hR' : LinearIndependent ℝ (fun idx (i : Fin d) ↦ (z idx i : ℝ)) := by
    convert hR using 1
    ext idx i; simp
  let e : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm
  have he : (fun idx ↦ intToEuclidean d (z idx)) = e ∘ (fun idx (i : Fin d) ↦ (z idx i : ℝ)) := by
    ext idx i; simp [e]
  rw [he]
  exact hR'.map' e.toLinearMap e.ker

private lemma exists_primitive_normal_spanning_of_finrank_le {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {D : Finset (Fin d → ℤ)} (hD_sub : D ⊆ intSymmBox d n)
    (hfr : Module.finrank ℝ
      (Submodule.span ℝ ((D.map (intToEuclidean d)) : Set (EuclideanSpace ℝ (Fin d)))) ≤ d - 1) :
    ∃ a : Fin d → ℤ, IsPrimitiveIntVec a ∧ D ⊆ intSymmHyperplane d n a ∧
      Module.finrank ℝ
        (Submodule.span ℝ
          (((intSymmHyperplane d n a).map (intToEuclidean d)) :
            Set (EuclideanSpace ℝ (Fin d)))) = d - 1 := by
  classical
  let castQ : (Fin d → ℤ) → (Fin d → ℚ) := fun x i ↦ (x i : ℚ)
  let D_Q : Set (Fin d → ℚ) := castQ '' (D : Set (Fin d → ℤ))
  obtain ⟨B₀, hB₀_sub, hB₀_span, hB₀_ind⟩ := exists_linearIndependent ℚ D_Q
  have hB₀_fin : B₀.Finite := (D.finite_toSet.image castQ).subset hB₀_sub
  have : Finite B₀ := hB₀_fin.to_subtype
  let _ : Fintype B₀ := Fintype.ofFinite B₀
  have hB₀_mem : ∀ b : B₀, ∃ z ∈ D, castQ z = b.1 := fun b ↦ hB₀_sub b.2
  let z₀ : B₀ → (Fin d → ℤ) := fun b ↦ (hB₀_mem b).choose
  have hz₀_mem : ∀ b : B₀, z₀ b ∈ D := fun b ↦ (hB₀_mem b).choose_spec.1
  have hz₀_cast : ∀ b : B₀, castQ (z₀ b) = b.1 := fun b ↦ (hB₀_mem b).choose_spec.2
  have hB₀_card_le : Fintype.card B₀ ≤ d - 1 := by
    let W_R : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ ((D.map (intToEuclidean d)) : Set (EuclideanSpace ℝ (Fin d)))
    have hz₀_eq : (fun b : B₀ ↦ fun i : Fin d ↦ (z₀ b i : ℚ)) = ((↑) : B₀ → Fin d → ℚ) :=
      funext fun b ↦ hz₀_cast b
    have hz₀_R_ind : LinearIndependent ℝ (fun b : B₀ ↦ intToEuclidean d (z₀ b)) :=
      linearIndependent_intToEuclidean_of_rat (hz₀_eq.symm ▸ hB₀_ind)
    let fW : B₀ → W_R := fun b ↦
      ⟨intToEuclidean d (z₀ b),
        Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (hz₀_mem b)))⟩
    exact (LinearIndependent.of_comp W_R.subtype hz₀_R_ind :
      LinearIndependent ℝ fW).fintype_card_le_finrank.trans hfr
  let stdZ : Fin d → (Fin d → ℤ) := fun j ↦ Pi.single j 1
  have hstdZ_mem : ∀ j : Fin d, stdZ j ∈ intSymmBox d n := fun j ↦
    mem_intSymmBox.mpr fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp only [stdZ, Pi.single_eq_same]; exact ⟨by omega, by omega⟩
      · simp only [stdZ, Pi.single_eq_of_ne hij]; exact ⟨by omega, by omega⟩
  let E_Q : Set (Fin d → ℚ) := Set.range (fun j : Fin d ↦ castQ (stdZ j))
  have hcast_std : ∀ j : Fin d, castQ (stdZ j) = Pi.single j (1 : ℚ) := by
    intro j; ext i
    by_cases hij : i = j
    · subst hij; simp [castQ, stdZ]
    · simp [castQ, stdZ, hij]
  have htop_BE : ⊤ ≤ Submodule.span ℚ (B₀ ∪ E_Q) := by
    intro w _
    have hw_eq : w = ∑ j : Fin d, w j • Pi.single j (1 : ℚ) := by ext i; simp [Pi.single_apply]
    rw [hw_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, hcast_std j⟩))
  have hs₀ : LinearIndepOn ℚ id B₀ := by
    simpa only [Subtype.range_coe] using hB₀_ind.linearIndepOn_id
  obtain ⟨B, hB_sub, hB₀_B, hBE_span, hB_ind_on⟩ :=
    exists_linearIndepOn_id_extension hs₀ (Set.subset_union_left : B₀ ⊆ B₀ ∪ E_Q)
  have hB_li : LinearIndependent ℚ ((↑) : B → Fin d → ℚ) := hB_ind_on.linearIndependent
  have hB_top : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : B → Fin d → ℚ)) := by
    rw [Subtype.range_coe]; exact htop_BE.trans (Submodule.span_le.mpr hBE_span)
  let b_full : Module.Basis B ℚ (Fin d → ℚ) := Module.Basis.mk hB_li hB_top
  have hb_full_apply : ∀ jb : B, b_full jb = jb.1 := Module.Basis.mk_apply hB_li hB_top
  have : Finite B := ((hB₀_fin.union (Set.finite_range _)).subset hB_sub).to_subtype
  let _ : Fintype B := Fintype.ofFinite B
  have hB_card : Fintype.card B = d := by
    have hfr_full := Module.finrank_eq_card_basis b_full
    rw [Module.finrank_pi, Fintype.card_fin] at hfr_full; exact hfr_full.symm
  let jOfB₀ : B₀ → B := fun b ↦ ⟨b.1, hB₀_B b.2⟩
  have hj_lt : #(Finset.univ.image jOfB₀) < #(Finset.univ : Finset B) :=
    calc
      #(Finset.univ.image jOfB₀) ≤ #(Finset.univ : Finset B₀) := Finset.card_image_le
      _ = Fintype.card B₀ := Finset.card_univ
      _ ≤ d - 1 := hB₀_card_le
      _ < d := by omega
      _ = #(Finset.univ : Finset B) := by rw [Finset.card_univ, hB_card]
  have hdiff_ne : ((Finset.univ : Finset B) \ Finset.univ.image jOfB₀).Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmpty
    exact hj_lt.not_ge (Finset.card_le_card hEmpty)
  obtain ⟨j_last, hj_last_mem⟩ := hdiff_ne
  have hj_last_not : j_last ∉ Finset.univ.image jOfB₀ := (Finset.mem_sdiff.mp hj_last_mem).2
  have hj_last_not_B₀ : j_last.1 ∉ B₀ := fun hb ↦
    hj_last_not (Finset.mem_image.mpr ⟨⟨j_last.1, hb⟩, Finset.mem_univ _, rfl⟩)
  let φ : (Fin d → ℚ) →ₗ[ℚ] ℚ := b_full.coord j_last
  let q : Fin d → ℚ := fun i ↦ φ (Pi.single i 1)
  have hφ_eq : ∀ w : Fin d → ℚ, φ w = ∑ i : Fin d, q i * w i := fun w ↦ by
    have hw_eq : w = ∑ i : Fin d, w i • Pi.single i (1 : ℚ) := by ext i; simp [Pi.single_apply]
    conv_lhs => rw [hw_eq]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hq_ne : q ≠ 0 := fun hq0 ↦ by
    have h1 : φ (b_full j_last) = 1 := by simp [φ]
    rw [hφ_eq, hq0] at h1; simp at h1
  obtain ⟨a, ha_prim, ha_iff⟩ := exists_primitive_intVec_of_ratVec hq_ne
  have hB₀_ker : B₀ ⊆ (LinearMap.ker φ : Set (Fin d → ℚ)) := fun u hu ↦ by
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    let jb : B := ⟨u, hB₀_B hu⟩
    have hne : jb ≠ j_last := fun h ↦ hj_last_not_B₀ (h ▸ hu)
    have hb_eq : u = b_full jb := (hb_full_apply jb).symm
    rw [hb_eq]; change b_full.repr (b_full jb) j_last = 0
    rw [b_full.repr_self, Finsupp.single_eq_of_ne' hne]
  have hD_hyp : D ⊆ intSymmHyperplane d n a := fun x hx ↦
    mem_intSymmHyperplane.mpr ⟨hD_sub hx, (ha_iff x).mpr <| by
      rw [← hφ_eq]
      exact Submodule.span_le.mpr hB₀_ker (hB₀_span ▸ Submodule.subset_span ⟨x, hx, rfl⟩)⟩
  let J' := (Finset.univ : Finset B).erase j_last
  have hJ'_mem : ∀ j : J', ∃ z ∈ intSymmHyperplane d n a, castQ z = j.1.1 := fun j ↦ by
    have hj_box : ∃ z ∈ intSymmBox d n, castQ z = j.1.1 := by
      rcases hB_sub j.1.2 with hb₀ | ⟨i, hi⟩
      · exact ⟨z₀ ⟨j.1.1, hb₀⟩, hD_sub (hz₀_mem ⟨j.1.1, hb₀⟩), hz₀_cast ⟨j.1.1, hb₀⟩⟩
      · exact ⟨stdZ i, hstdZ_mem i, hi⟩
    obtain ⟨z, hz_box, hz_eq⟩ := hj_box
    refine ⟨z, mem_intSymmHyperplane.mpr ⟨hz_box, (ha_iff z).mpr ?_⟩, hz_eq⟩
    change ∑ i : Fin d, q i * (castQ z i) = 0
    rw [← hφ_eq, hz_eq, (hb_full_apply j.1).symm]
    change b_full.repr (b_full j.1) j_last = 0
    rw [b_full.repr_self, Finsupp.single_eq_of_ne' (Finset.ne_of_mem_erase j.2)]
  let zJ : J' → (Fin d → ℤ) := fun j ↦ (hJ'_mem j).choose
  have hzJ_mem : ∀ j : J', zJ j ∈ intSymmHyperplane d n a := fun j ↦ (hJ'_mem j).choose_spec.1
  have hzJ_cast : ∀ j : J', castQ (zJ j) = j.1.1 := fun j ↦ (hJ'_mem j).choose_spec.2
  let W_S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ
      (((intSymmHyperplane d n a).map (intToEuclidean d)) : Set (EuclideanSpace ℝ (Fin d)))
  have hlb : d - 1 ≤ Module.finrank ℝ W_S := by
    have hzJ_Q_ind : LinearIndependent ℚ (fun j : J' ↦ castQ (zJ j)) := by
      have hsub_ind : LinearIndependent ℚ (fun j : J' ↦ b_full j.1) :=
        b_full.linearIndependent.comp (fun j : J' ↦ j.1) (fun _ _ h ↦ Subtype.ext h)
      have heq_fn : (fun j : J' ↦ castQ (zJ j)) = fun j : J' ↦ b_full j.1 :=
        funext fun j ↦ (hzJ_cast j).trans (hb_full_apply j.1).symm
      exact heq_fn ▸ hsub_ind
    have hzJ_R_ind : LinearIndependent ℝ (fun j : J' ↦ intToEuclidean d (zJ j)) :=
      linearIndependent_intToEuclidean_of_rat hzJ_Q_ind
    let fS : J' → W_S := fun j ↦
      ⟨intToEuclidean d (zJ j),
        Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (hzJ_mem j)))⟩
    have hfS_ind : LinearIndependent ℝ fS := LinearIndependent.of_comp W_S.subtype hzJ_R_ind
    have hcard_J' : Fintype.card J' = d - 1 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ j_last), Finset.card_univ,
        hB_card]
    simpa [hcard_J'] using hfS_ind.fintype_card_le_finrank
  exact ⟨a, ha_prim, hD_hyp,
    le_antisymm (finrank_span_intSymmHyperplane_le n ha_prim.ne_zero) hlb⟩

private def intSupNormSphere (d s : ℕ) : Finset (Fin d → ℤ) :=
  (intSymmBox d s).filter fun a ↦ intSupNorm a = s

private lemma mem_intSupNormSphere {d s : ℕ} {a : Fin d → ℤ} :
    a ∈ intSupNormSphere d s ↔ intSupNorm a = s := by
  simp only [intSupNormSphere, Finset.mem_filter, mem_intSymmBox, and_iff_right_iff_imp]
  intro hs i
  have hi : (a i).natAbs ≤ s := hs ▸ natAbs_le_intSupNorm a i
  omega

private lemma card_intSupNormSphere_le {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) :
    #(intSupNormSphere d s) ≤ 2 * d * (3 * s) ^ (d - 1) := by
  classical
  let extCoord : ∀ (i₀ : Fin d), ℤ → ({i : Fin d // i ≠ i₀} → ℤ) → (Fin d → ℤ) :=
    fun i₀ v₀ y i ↦ if h : i = i₀ then v₀ else y ⟨i, h⟩
  let face : Fin d × Bool → Finset (Fin d → ℤ) := fun p ↦
    (Fintype.piFinset fun _ : {i : Fin d // i ≠ p.1} ↦ Finset.Icc (-(s : ℤ)) (s : ℤ)).image
      (extCoord p.1 (if p.2 then (s : ℤ) else -(s : ℤ)))
  have hcov : intSupNormSphere d s ⊆ (Finset.univ : Finset (Fin d × Bool)).biUnion face := by
    intro a ha
    have ha_s : intSupNorm a = s := mem_intSupNormSphere.mp ha
    obtain ⟨i₀, hai₀⟩ := exists_natAbs_eq_intSupNorm hd a
    rw [ha_s] at hai₀
    rw [Finset.mem_biUnion]
    have hy_mem :
        (fun j : {i : Fin d // i ≠ i₀} ↦ a j.1) ∈
          Fintype.piFinset fun _ : {i : Fin d // i ≠ i₀} ↦ Finset.Icc (-(s : ℤ)) (s : ℤ) := by
      rw [Fintype.mem_piFinset]
      intro j
      have hj := ha_s ▸ natAbs_le_intSupNorm a j.1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rcases Int.natAbs_eq (a i₀) with hpos | hneg
    · refine ⟨(i₀, true), Finset.mem_univ _, Finset.mem_image.mpr ⟨fun j ↦ a j.1, hy_mem, ?_⟩⟩
      ext i
      by_cases hi : i = i₀
      · subst hi
        simp only [extCoord, ↓reduceDIte, ↓reduceIte]
        omega
      · simp [extCoord, hi]
    · refine ⟨(i₀, false), Finset.mem_univ _, Finset.mem_image.mpr ⟨fun j ↦ a j.1, hy_mem, ?_⟩⟩
      ext i
      by_cases hi : i = i₀
      · subst hi
        simp only [extCoord, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        omega
      · simp [extCoord, hi]
  calc
    #(intSupNormSphere d s) ≤ #((Finset.univ : Finset (Fin d × Bool)).biUnion face) :=
      Finset.card_le_card hcov
    _ ≤ ∑ p : Fin d × Bool, #(face p) := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin d × Bool, (2 * s + 1) ^ (d - 1) := by
      refine Finset.sum_le_sum fun p _ ↦ Finset.card_image_le.trans ?_
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, card_subtype_ne_fin p.1,
        Int.card_Icc]
      exact le_of_eq (by congr 1; omega)
    _ = 2 * d * (2 * s + 1) ^ (d - 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, smul_eq_mul]
      ring
    _ ≤ 2 * d * (3 * s) ^ (d - 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

private lemma sum_inv_sq_Icc_succ_le (k : ℕ) :
    ∑ s ∈ Finset.Icc 1 (k + 1), (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 - 1 / ((k + 1 : ℕ) : ℝ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 2)]
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hdiv :
        1 / ((k + 2 : ℕ) : ℝ) ^ 2 + 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
      rw [div_add_div _ _ (pow_ne_zero 2 hk2.ne') hk2.ne',
        div_le_div_iff₀ (mul_pos (pow_pos hk2 2) hk2) hk1]
      push_cast; nlinarith
    linarith

private lemma sum_inv_sq_Icc_le (M : ℕ) :
    ∑ s ∈ Finset.Icc 1 M, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 := by
  cases M with
  | zero => simp
  | succ k =>
    have h := sum_inv_sq_Icc_succ_le k
    have hpos : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    linarith

/-- The finite family of $m$-element subsets of `latticeCube d n` that lie on a common
hyperplane in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def cohyperplanarSubsets (d n m : ℕ) :
    Finset (Finset (EuclideanSpace ℝ (Fin d))) :=
  @Finset.filter _ (fun T ↦ LiesOnHyperplane d T) (Classical.decPred _)
    ((latticeCube d n).powersetCard m)

/-- Definitional unfolding of `cohyperplanarSubsets` under any `DecidablePred` instance. -/
theorem cohyperplanarSubsets_def (d n m : ℕ) [DecidablePred (LiesOnHyperplane d)] :
    cohyperplanarSubsets d n m =
      ((latticeCube d n).powersetCard m).filter fun T ↦ LiesOnHyperplane d T := by
  unfold cohyperplanarSubsets
  congr!

/-- Membership characterization for `cohyperplanarSubsets`. -/
@[simp, grind =]
theorem mem_cohyperplanarSubsets {d n m : ℕ} {T : Finset (EuclideanSpace ℝ (Fin d))} :
    T ∈ cohyperplanarSubsets d n m ↔
      T ⊆ latticeCube d n ∧ #T = m ∧ LiesOnHyperplane d T := by
  simp [cohyperplanarSubsets, and_assoc]

/-- For any subset $P \subseteq [n]^d$, the $m$-element subsets of $P$ lying on a common hyperplane
are precisely the members of `cohyperplanarSubsets d n m` contained in $P$. -/
theorem subset_and_mem_cohyperplanarSubsets_iff {d n m : ℕ}
    {P T : Finset (EuclideanSpace ℝ (Fin d))} (hP : P ⊆ latticeCube d n) :
    (T ⊆ P ∧ T ∈ cohyperplanarSubsets d n m) ↔
      T ⊆ P ∧ #T = m ∧ LiesOnHyperplane d T := by
  rw [mem_cohyperplanarSubsets]
  exact ⟨fun ⟨hTP, _, hc, hl⟩ ↦ ⟨hTP, hc, hl⟩, fun ⟨hTP, hc, hl⟩ ↦ ⟨hTP, hTP.trans hP, hc, hl⟩⟩

/-- Explicit upper bound on the number of $(d + 2)$-element subsets of `latticeCube d n` lying on
a common hyperplane for $d \ge 2$ and $n \ge 1$. -/
theorem card_cohyperplanarSubsets_le {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (#(cohyperplanarSubsets d n (d + 2)) : ℝ) ≤
      4 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * (d : ℝ) + 1) ^ (d ^ 2 - 1) *
        (n : ℝ) ^ (d ^ 2 + d - 1) := by
  classical
  let M : ℕ := ((2 * d + 1) * n) ^ (d - 1)
  let validNormals : ℕ → Finset (Fin d → ℤ) := fun s ↦
    (intSupNormSphere d s).filter fun a ↦
      IsPrimitiveIntVec a ∧
        Module.finrank ℝ
          (Submodule.span ℝ
            (((intSymmHyperplane d n a).map (intToEuclidean d)) :
              Set (EuclideanSpace ℝ (Fin d)))) = d - 1
  let reconstruct : (Fin d → ℤ) → Finset (Fin d → ℤ) → Finset (EuclideanSpace ℝ (Fin d)) :=
    fun x₀ D ↦ insert (intToEuclidean d x₀) (D.image fun y ↦ intToEuclidean d (x₀ + y))
  have hcov :
      cohyperplanarSubsets d n (d + 2) ⊆
        (intGridCube d n).biUnion fun x₀ ↦
          (Finset.Icc 1 M).biUnion fun s ↦
            (validNormals s).biUnion fun a ↦
              ((intSymmHyperplane d n a).powersetCard (d + 1)).image (reconstruct x₀) := by
    intro T hT
    rcases mem_cohyperplanarSubsets.mp hT with ⟨hT_cube, hT_card, hT_hyp⟩
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < #T)
    obtain ⟨x₀, hx₀, rfl⟩ := mem_latticeCube.mp (hT_cube hp₀)
    let T' : Finset (EuclideanSpace ℝ (Fin d)) := T.erase (intToEuclidean d x₀)
    have hT'_card : #T' = d + 1 := by rw [Finset.card_erase_of_mem hp₀, hT_card]; omega
    let g : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun y ↦ intToEuclidean d (x₀ + y)
    have hg_inj : Function.Injective g := fun y₁ y₂ h ↦
      add_left_cancel (intToEuclidean_injective d h)
    let D : Finset (Fin d → ℤ) := (intSymmBox d n).filter fun y ↦ g y ∈ T'
    have hD_img : D.image g = T' := by
      ext p
      simp only [D, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨_, ⟨_, hyT'⟩, hgy⟩ ↦ hgy ▸ hyT', fun hpT' ↦ ?_⟩
      obtain ⟨x, hx, rfl⟩ := mem_latticeCube.mp (hT_cube (Finset.erase_subset _ _ hpT'))
      refine ⟨x - x₀, ⟨?_, by simpa [g, add_sub_cancel] using hpT'⟩, by simp [g, add_sub_cancel]⟩
      rw [mem_intSymmBox]; intro i
      have hx_i := mem_intGridCube.mp hx i; have hx₀_i := mem_intGridCube.mp hx₀ i
      simp only [Pi.sub_apply]; exact ⟨by omega, by omega⟩
    have hD_card : #D = d + 1 := by
      rw [← hT'_card, ← hD_img, Finset.card_image_of_injective D hg_inj]
    have hD_fr :
        Module.finrank ℝ
          (Submodule.span ℝ ((D.map (intToEuclidean d)) : Set (EuclideanSpace ℝ (Fin d)))) ≤
          d - 1 := by
      have hspan_le :
          Submodule.span ℝ ((D.map (intToEuclidean d)) : Set (EuclideanSpace ℝ (Fin d))) ≤
            vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [Submodule.span_le]; intro v hv
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
        have hyT : g y ∈ (T : Set (EuclideanSpace ℝ (Fin d))) :=
          Finset.erase_subset _ _ (Finset.mem_filter.mp hy).2
        have hv_eq : intToEuclidean d y = g y -ᵥ intToEuclidean d x₀ := by
          simp [g, intToEuclidean_add]
        exact hv_eq ▸ vsub_mem_vectorSpan ℝ hyT hp₀
      exact (Submodule.finrank_mono hspan_le).trans
        ((liesOnHyperplane_iff_finrank_vectorSpan_le (by omega : 1 ≤ d)).mp hT_hyp)
    obtain ⟨a, ha_prim, hD_hyp, ha_span⟩ :=
      exists_primitive_normal_spanning_of_finrank_le hd hn (Finset.filter_subset _ _) hD_fr
    let s : ℕ := intSupNorm a
    have hs_ge : 1 ≤ s := ha_prim.intSupNorm_pos
    have hs_le : s ≤ M := intSupNorm_le_of_finrank_intSymmHyperplane hd hn ha_prim ha_span
    refine Finset.mem_biUnion.mpr ⟨x₀, hx₀, Finset.mem_biUnion.mpr
      ⟨s, Finset.mem_Icc.mpr ⟨hs_ge, hs_le⟩, Finset.mem_biUnion.mpr
        ⟨a, Finset.mem_filter.mpr ⟨mem_intSupNormSphere.mpr rfl, ha_prim, ha_span⟩,
          Finset.mem_image.mpr ⟨D, Finset.mem_powersetCard.mpr ⟨hD_hyp, hD_card⟩, ?_⟩⟩⟩⟩
    dsimp only [reconstruct]; rw [hD_img, Finset.insert_erase hp₀]
  let K₁ : ℝ := (2 * (d : ℝ) + 1) ^ (d - 1)
  have hK₁_pow : K₁ ^ (d + 1) = (2 * (d : ℝ) + 1) ^ (d ^ 2 - 1) := by
    dsimp only [K₁]; rw [← pow_mul]; congr 1
    zify [show 1 ≤ d by omega, show 1 ≤ d ^ 2 by nlinarith]; ring
  have hn_pow : ((n : ℝ) ^ (d - 1)) ^ (d + 1) = (n : ℝ) ^ (d ^ 2 - 1) := by
    rw [← pow_mul]; congr 1
    zify [show 1 ≤ d by omega, show 1 ≤ d ^ 2 by nlinarith]; ring
  have hinner_a : ∀ s ∈ Finset.Icc 1 M, ∀ a ∈ validNormals s,
      (#((intSymmHyperplane d n a).powersetCard (d + 1)) : ℝ) ≤
        (2 * (d : ℝ) + 1) ^ (d ^ 2 - 1) * (n : ℝ) ^ (d ^ 2 - 1) / (s : ℝ) ^ (d + 1) := by
    intro s _ a ha
    have ha' := Finset.mem_filter.mp ha
    have hs_eq : intSupNorm a = s := mem_intSupNormSphere.mp ha'.1
    have hnat_choose :
        #((intSymmHyperplane d n a).powersetCard (d + 1)) ≤
          #(intSymmHyperplane d n a) ^ (d + 1) := by
      rw [Finset.card_powersetCard]; exact Nat.choose_le_pow _ _
    have hcard_le := card_intSymmHyperplane_le hd hn ha'.2.1 ha'.2.2
    rw [hs_eq] at hcard_le
    calc
      (#((intSymmHyperplane d n a).powersetCard (d + 1)) : ℝ) ≤
          ((#(intSymmHyperplane d n a) ^ (d + 1) : ℕ) : ℝ) := by exact_mod_cast hnat_choose
      _ = (#(intSymmHyperplane d n a) : ℝ) ^ (d + 1) := by push_cast; rfl
      _ ≤ (K₁ * (n : ℝ) ^ (d - 1) / (s : ℝ)) ^ (d + 1) := by gcongr
      _ = (2 * (d : ℝ) + 1) ^ (d ^ 2 - 1) * (n : ℝ) ^ (d ^ 2 - 1) / (s : ℝ) ^ (d + 1) := by
        rw [div_pow, mul_pow, hK₁_pow, hn_pow]
  let B_const : ℝ :=
    2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * (d : ℝ) + 1) ^ (d ^ 2 - 1) * (n : ℝ) ^ (d ^ 2 - 1)
  have hinner_s : ∀ s ∈ Finset.Icc 1 M,
      (∑ a ∈ validNormals s, (#((intSymmHyperplane d n a).powersetCard (d + 1)) : ℝ)) ≤
        B_const * ((1 : ℝ) / (s : ℝ) ^ 2) := by
    intro s hs
    have hs_ge : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_ge
    have hnorm_card : (#(validNormals s) : ℝ) ≤ 2 * (d : ℝ) * (3 * (s : ℝ)) ^ (d - 1) := by
      have hsub : #(validNormals s) ≤ #(intSupNormSphere d s) := Finset.card_filter_le _ _
      have hle := hsub.trans (card_intSupNormSphere_le (by omega : 1 ≤ d) hs_ge)
      have hR : (#(validNormals s) : ℝ) ≤ ((2 * d * (3 * s) ^ (d - 1) : ℕ) : ℝ) := by
        exact_mod_cast hle
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hR
    calc
      (∑ a ∈ validNormals s, (#((intSymmHyperplane d n a).powersetCard (d + 1)) : ℝ)) ≤
          ∑ _ ∈ validNormals s,
            ((2 * (d : ℝ) + 1) ^ (d ^ 2 - 1) * (n : ℝ) ^ (d ^ 2 - 1) / (s : ℝ) ^ (d + 1)) :=
        Finset.sum_le_sum (hinner_a s hs)
      _ = (#(validNormals s) : ℝ) *
            ((2 * (d : ℝ) + 1) ^ (d ^ 2 - 1) * (n : ℝ) ^ (d ^ 2 - 1) / (s : ℝ) ^ (d + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (d : ℝ) * (3 * (s : ℝ)) ^ (d - 1)) *
            ((2 * (d : ℝ) + 1) ^ (d ^ 2 - 1) * (n : ℝ) ^ (d ^ 2 - 1) / (s : ℝ) ^ (d + 1)) := by
        gcongr
      _ = B_const * ((1 : ℝ) / (s : ℝ) ^ 2) := by
        have hexp : (s : ℝ) ^ (d + 1) = (s : ℝ) ^ (d - 1) * (s : ℝ) ^ 2 := by
          rw [← pow_add]; congr 1; omega
        have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
        have hspow_ne : (s : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero _ hs_ne
        dsimp only [B_const]; rw [mul_pow, hexp]; field_simp [hs_ne, hspow_ne]
  have hnat_total :
      #(cohyperplanarSubsets d n (d + 2)) ≤
        ∑ x₀ ∈ intGridCube d n, ∑ s ∈ Finset.Icc 1 M, ∑ a ∈ validNormals s,
          #((intSymmHyperplane d n a).powersetCard (d + 1)) :=
    (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le))))
  calc
    (#(cohyperplanarSubsets d n (d + 2)) : ℝ) ≤
        ∑ _ ∈ intGridCube d n, ∑ s ∈ Finset.Icc 1 M, ∑ a ∈ validNormals s,
          (#((intSymmHyperplane d n a).powersetCard (d + 1)) : ℝ) := by
      exact_mod_cast hnat_total
    _ ≤ ∑ _ ∈ intGridCube d n, ∑ s ∈ Finset.Icc 1 M, B_const * ((1 : ℝ) / (s : ℝ) ^ 2) :=
      Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum hinner_s
    _ = (n : ℝ) ^ d * (B_const * ∑ s ∈ Finset.Icc 1 M, (1 : ℝ) / (s : ℝ) ^ 2) := by
      rw [Finset.sum_const, card_intGridCube, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
    _ ≤ (n : ℝ) ^ d * (B_const * 2) := by
      have hB_nonneg : 0 ≤ B_const := by positivity
      gcongr; exact sum_inv_sq_Icc_le M
    _ = 4 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * (d : ℝ) + 1) ^ (d ^ 2 - 1) *
          (n : ℝ) ^ (d ^ 2 + d - 1) := by
      have hpow_n : (n : ℝ) ^ d * (n : ℝ) ^ (d ^ 2 - 1) = (n : ℝ) ^ (d ^ 2 + d - 1) := by
        rw [← pow_add]; congr 1
        have : 1 ≤ d ^ 2 := by nlinarith
        omega
      dsimp only [B_const]
      rw [show (n : ℝ) ^ d * (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) *
            (2 * (d : ℝ) + 1) ^ (d ^ 2 - 1) * (n : ℝ) ^ (d ^ 2 - 1) * 2) =
          4 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * (2 * (d : ℝ) + 1) ^ (d ^ 2 - 1) *
            ((n : ℝ) ^ d * (n : ℝ) ^ (d ^ 2 - 1)) by ring, hpow_n]

/-- For every dimension $d \in \mathbb{N}$, there exists a constant $C > 0$ such that for all
$n \in \mathbb{N}$, the number of $(d + 2)$-element subsets of $[n]^d$ lying on a common
hyperplane is at most $C n^{d^2 + d - 1}$. -/
theorem exists_cohyperplanarSubsets_bound (d : ℕ) :
    ∃ C > (0 : ℝ), ∀ n : ℕ,
      (#(cohyperplanarSubsets d n (d + 2)) : ℝ) ≤ C * (n : ℝ) ^ (d ^ 2 + d - 1) := by
  rcases d with _ | _ | d'
  · refine ⟨1, zero_lt_one, fun n ↦ ?_⟩
    have hempty : cohyperplanarSubsets 0 n 2 = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun T hT ↦ by
        rcases mem_cohyperplanarSubsets.mp hT with ⟨hT_sub, hT_card, _⟩
        have hle := (Finset.card_le_card hT_sub).trans_eq
          ((card_latticeCube 0 n).trans (pow_zero n))
        omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  · refine ⟨1, zero_lt_one, fun n ↦ ?_⟩
    have hempty : cohyperplanarSubsets 1 n 3 = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun T hT ↦ by
        rcases mem_cohyperplanarSubsets.mp hT with ⟨_, hT_card, hT_hyp⟩
        obtain ⟨H, hH, hTH⟩ := liesOnHyperplane_iff.mp hT_hyp
        obtain ⟨a, b, ha, rfl⟩ := (isHyperplane_iff_exists_inner_eq (by decide)).mp hH
        have ha0 : a.ofLp 0 ≠ 0 := fun h0 ↦ ha (PiLp.ext fun i ↦ by fin_cases i; exact h0)
        have hle : #T ≤ 1 := Finset.card_le_one.mpr fun p hp q hq ↦ by
          have hp' : p.ofLp 0 * a.ofLp 0 = b := by simpa [PiLp.inner_apply] using hTH hp
          have hq' : q.ofLp 0 * a.ofLp 0 = b := by simpa [PiLp.inner_apply] using hTH hq
          have hpq : p.ofLp 0 = q.ofLp 0 := mul_right_cancel₀ ha0 (hp'.trans hq'.symm)
          exact PiLp.ext fun i ↦ by fin_cases i; exact hpq
        omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
  · have hd : 2 ≤ d' + 2 := by omega
    refine ⟨4 * ((d' + 2 : ℕ) : ℝ) * (3 : ℝ) ^ (d' + 2 - 1) *
      (2 * ((d' + 2 : ℕ) : ℝ) + 1) ^ ((d' + 2) ^ 2 - 1), by positivity, fun n ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · have hempty : cohyperplanarSubsets (d' + 2) 0 (d' + 4) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun T hT ↦ by
          rcases mem_cohyperplanarSubsets.mp hT with ⟨hT_sub, hT_card, _⟩
          rw [latticeCube_zero (by omega), Finset.subset_empty] at hT_sub
          rw [hT_sub, Finset.card_empty] at hT_card; omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
    · exact card_cohyperplanarSubsets_le hd (Nat.pos_of_ne_zero hn0)

/-- The finite family of injective $m$-tuples in `latticeCube d n` whose points lie on a common
hyperplane in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def cohyperplanarTuples (d n m : ℕ) :
    Finset (Fin m → latticeCube d n) :=
  @Finset.filter _
    (fun f : Fin m → latticeCube d n ↦
      Function.Injective f ∧ ∃ H, IsHyperplane d H ∧ ∀ i : Fin m, (f i).1 ∈ H)
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `cohyperplanarTuples` under any `DecidablePred` instance. -/
theorem cohyperplanarTuples_def (d n m : ℕ)
    [DecidablePred fun f : Fin m → latticeCube d n ↦
      Function.Injective f ∧ ∃ H, IsHyperplane d H ∧ ∀ i : Fin m, (f i).1 ∈ H] :
    cohyperplanarTuples d n m =
      Finset.univ.filter fun f : Fin m → latticeCube d n ↦
        Function.Injective f ∧ ∃ H, IsHyperplane d H ∧ ∀ i : Fin m, (f i).1 ∈ H := by
  unfold cohyperplanarTuples
  congr!

/-- Membership characterization for `cohyperplanarTuples`. -/
@[simp, grind =]
theorem mem_cohyperplanarTuples {d n m : ℕ} {f : Fin m → latticeCube d n} :
    f ∈ cohyperplanarTuples d n m ↔
      Function.Injective f ∧ ∃ H, IsHyperplane d H ∧ ∀ i : Fin m, (f i).1 ∈ H := by
  simp [cohyperplanarTuples]

/-- Equivalence of membership in `cohyperplanarTuples` with `LiesOnHyperplane` on the image finset
of the tuple. -/
theorem mem_cohyperplanarTuples_iff_liesOnHyperplane {d n m : ℕ}
    [DecidableEq (EuclideanSpace ℝ (Fin d))] {f : Fin m → latticeCube d n} :
    f ∈ cohyperplanarTuples d n m ↔
      Function.Injective f ∧
        LiesOnHyperplane d (Finset.univ.image fun i : Fin m ↦ (f i).1) := by
  rw [mem_cohyperplanarTuples, liesOnHyperplane_iff]
  refine and_congr_right fun _ ↦ exists_congr fun H ↦ and_congr_right fun _ ↦
    ⟨fun h _ hp ↦ ?_, fun h i ↦ h (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact h i

/-- The number of injective co-hyperplanar $m$-tuples in `latticeCube d n` equals $m!$ times the
number of co-hyperplanar $m$-element subsets of `latticeCube d n`. -/
theorem card_cohyperplanarTuples (d n m : ℕ) :
    #(cohyperplanarTuples d n m) = m.factorial * #(cohyperplanarSubsets d n m) := by
  classical
  let S := cohyperplanarSubsets d n m
  let e : ∀ T : {T // T ∈ S}, Fin m ≃ T.1 := fun T ↦
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, (mem_cohyperplanarSubsets.mp T.2).2.1])).symm
  let Φ : {T // T ∈ S} × Equiv.Perm (Fin m) → (Fin m → latticeCube d n) :=
    fun p i ↦ ⟨(e p.1 (p.2 i)).1, (mem_cohyperplanarSubsets.mp p.1.2).1 (e p.1 (p.2 i)).2⟩
  have hΦ_img : ∀ p : {T // T ∈ S} × Equiv.Perm (Fin m),
      Finset.univ.image (fun i : Fin m ↦ (Φ p i).1) = p.1.1 := fun p ↦ by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Φ]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e p.1 (p.2 i)).2,
      fun hx ↦ ⟨p.2.symm ((e p.1).symm ⟨x, hx⟩), by simp⟩⟩
  let dom : Finset ({T // T ∈ S} × Equiv.Perm (Fin m)) :=
    S.attach ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin m)))
  have hmaps : Set.MapsTo Φ dom (cohyperplanarTuples d n m) := fun p _ ↦ by
    rw [Finset.mem_coe, mem_cohyperplanarTuples]
    obtain ⟨H, hH, hsubH⟩ := liesOnHyperplane_iff.mp (mem_cohyperplanarSubsets.mp p.1.2).2.2
    refine ⟨fun i j hij ↦ ?_, H, hH, fun i ↦ hsubH (e p.1 (p.2 i)).2⟩
    exact p.2.injective ((e p.1).injective
      (Subtype.ext (congr_arg (Subtype.val : latticeCube d n → _) hij)))
  have hinj : Set.InjOn Φ dom := fun ⟨T₁, σ₁⟩ _ ⟨T₂, σ₂⟩ _ hEq ↦ by
    have hT_eq : T₁ = T₂ := Subtype.ext (by rw [← hΦ_img (T₁, σ₁), ← hΦ_img (T₂, σ₂), hEq])
    subst hT_eq
    refine Prod.ext rfl (Equiv.ext fun i ↦ (e T₁).injective (Subtype.ext ?_))
    exact congr_arg (Subtype.val : latticeCube d n → _) (congr_fun hEq i)
  have hsurj : Set.SurjOn Φ dom (cohyperplanarTuples d n m) := fun f hf ↦ by
    rcases mem_cohyperplanarTuples.mp hf with ⟨hf_inj, H, hH, hf_H⟩
    let T : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image fun i : Fin m ↦ (f i).1
    have hf_val_inj : Function.Injective (fun i : Fin m ↦ (f i).1) :=
      fun i j hij ↦ hf_inj (Subtype.ext hij)
    have hT_card : #T = m := by
      rw [Finset.card_image_of_injective _ hf_val_inj, Finset.card_univ, Fintype.card_fin]
    have hT_mem : T ∈ S := by
      rw [mem_cohyperplanarSubsets, liesOnHyperplane_iff]
      refine ⟨fun x hx ↦ ?_, hT_card, H, hH, fun x hx ↦ ?_⟩
      · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (f i).2
      · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hf_H i
    let T_sub : {T // T ∈ S} := ⟨T, hT_mem⟩
    let g : Fin m → T := fun i ↦ ⟨(f i).1, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hg_inj : Function.Injective g := fun i j hij ↦
      hf_inj (Subtype.ext (congr_arg (Subtype.val : T → _) hij))
    have hg_bij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr
        ⟨hg_inj, by rw [Fintype.card_fin, Fintype.card_coe, hT_card]⟩
    let σ : Equiv.Perm (Fin m) := (Equiv.ofBijective g hg_bij).trans (e T_sub).symm
    refine ⟨(T_sub, σ), Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩), ?_⟩
    ext i; simp [Φ, σ, g]
  calc
    #(cohyperplanarTuples d n m) = #dom := (Finset.card_nbij Φ hmaps hinj hsurj).symm
    _ = #S * m.factorial := by
      rw [Finset.card_product, Finset.card_attach, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin]
    _ = m.factorial * #S := Nat.mul_comm _ _

/-- For every dimension $d \in \mathbb{N}$, there exists a constant $C > 0$ such that for all
$n \in \mathbb{N}$, the number of injective $(d + 2)$-tuples in $[n]^d$ lying on a common
hyperplane is at most $C n^{d^2 + d - 1}$. -/
theorem exists_cohyperplanarTuples_bound (d : ℕ) :
    ∃ C > (0 : ℝ), ∀ n : ℕ,
      (#(cohyperplanarTuples d n (d + 2)) : ℝ) ≤ C * (n : ℝ) ^ (d ^ 2 + d - 1) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_cohyperplanarSubsets_bound d
  have hfact_pos : (0 : ℝ) < ((d + 2).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (d + 2))
  refine ⟨((d + 2).factorial : ℝ) * C₀, mul_pos hfact_pos hC₀_pos, fun n ↦ ?_⟩
  rw [card_cohyperplanarTuples, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC₀ n) hfact_pos.le

/-! ### 5. Concrete $3$-Dimensional Non-Vacuity Benchmarks -/

/-- The diagonal-difference vector $(1, -1, 0) \in \mathbb{Z}^3$ is primitive with
$\ell_\infty$ norm $1$. -/
theorem isPrimitiveIntVec_diagNormal3 :
    IsPrimitiveIntVec (![1, -1, 0] : Fin 3 → ℤ) ∧
      intSupNorm (![1, -1, 0] : Fin 3 → ℤ) = 1 := by
  constructor
  · rw [isPrimitiveIntVec_iff]; decide
  · rw [intSupNorm_def]; decide

/-- For every $n \ge 1$, the centered hyperplane slice
`intSymmHyperplane 3 n ![1, -1, 0]` spans a $2$-dimensional real subspace of $\mathbb{R}^3$,
witnessing joint satisfiability of the hypotheses of `card_intHyperplaneCube_le` and
`card_intSymmHyperplane_mul_intSupNorm_le`. -/
theorem finrank_span_intSymmHyperplane_diagNormal3 {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ
      (Submodule.span ℝ
        (((intSymmHyperplane 3 n ![1, -1, 0]).map (intToEuclidean 3)) :
          Set (EuclideanSpace ℝ (Fin 3)))) = 2 := by
  let a : Fin 3 → ℤ := ![1, -1, 0]
  let v₁ : Fin 3 → ℤ := ![1, 1, 0]
  let v₂ : Fin 3 → ℤ := ![0, 0, 1]
  have hv₁_mem : v₁ ∈ intSymmHyperplane 3 n a := by
    rw [mem_intSymmHyperplane, mem_intSymmBox]
    refine ⟨fun i ↦ ?_, by decide⟩
    fin_cases i <;> simp [v₁] <;> omega
  have hv₂_mem : v₂ ∈ intSymmHyperplane 3 n a := by
    rw [mem_intSymmHyperplane, mem_intSymmBox]
    refine ⟨fun i ↦ ?_, by decide⟩
    fin_cases i <;> simp [v₂]; omega
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Submodule.span ℝ
      (((intSymmHyperplane 3 n a).map (intToEuclidean 3)) : Set (EuclideanSpace ℝ (Fin 3)))
  have hlb : 2 ≤ Module.finrank ℝ W := by
    let f : Fin 2 → W :=
      ![⟨intToEuclidean 3 v₁,
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hv₁_mem))⟩,
        ⟨intToEuclidean 3 v₂,
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hv₂_mem))⟩]
    have hli : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hg' := congr_arg Subtype.val hg
      simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
        Submodule.coe_zero, f, Matrix.cons_val_zero, Matrix.cons_val_one] at hg'
      fin_cases i
      · simpa [v₁, v₂] using congr_fun (congr_arg WithLp.ofLp hg') 0
      · simpa [v₁, v₂] using congr_fun (congr_arg WithLp.ofLp hg') 2
    simpa using hli.fintype_card_le_finrank
  exact le_antisymm (finrank_span_intSymmHyperplane_le n isPrimitiveIntVec_diagNormal3.1.ne_zero)
    hlb

end Papers.arxiv_2412_02866
