module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanpeng Gao, Shengda Liu, Yu-Zhe Liu,
   Yucheng Wang, "Normed modules and The Stieltjes integrations of functions defined on
   finite-dimensional algebras", arXiv:2406.00161v1, https://arxiv.org/abs/2406.00161. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00161.AlgebraIntegrals
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Riemann–Stieltjes Integration and Strict-Partition Equivalence

Foundational Riemann–Stieltjes integration infrastructure supporting Section 4 (`sect:app`) of
Gao, Liu, Liu, and Wang (`arXiv:2406.00161v1`):

* `Papers.«arxiv-2406.00161».TaggedPartition`, `riemannStieltjesSum`, `partitionMesh`,
  `HasRiemannStieltjesIntegral`: tagged partitions of `[a, b]`, Riemann–Stieltjes sums
  $S(P, f, \varphi)$, mesh size $\lambda(P)$, and convergence
  $\lim_{\lambda(P) \to 0} S(P, f, \varphi) = I$.
* `Papers.«arxiv-2406.00161».StrictMonoTaggedPartition`,
  `hasRiemannStieltjesIntegral_iff_strictMono`: strictly increasing partitions
  $a = t_0 < t_1 < \dots < t_n = b$ (`main.tex` line 1355) and proof that convergence over
  strictly monotone partitions is equivalent to convergence over monotone partitions whenever
  `a < b`.
* `Papers.«arxiv-2406.00161».hasRiemannStieltjesIntegral_stieltjesFunction`: equality of the
  Riemann–Stieltjes integral $(\mathrm{R\text{-}S})\int_a^b f(x)\,d\varphi(x)$ with the
  Lebesgue–Stieltjes integral $\int_{(a, b]} f \, d\mu_\varphi$ for every `φ : StieltjesFunction ℝ`
  and every function `f` continuous on `[a, b]`.
* `Papers.«arxiv-2406.00161».hasRiemannStieltjesIntegral_of_hasDerivAt`: equality of the
  Riemann–Stieltjes integral $(\mathrm{R\text{-}S})\int_a^b f(x)\,d\varphi(x)$ with the weighted
  Lebesgue integral $\int_a^b f(x)\,\varphi'(x)\,dx$ when `φ` has a continuous non-negative
  derivative `φ'` on `[a, b]`.

All paper-specific definitions and theorems are placed in `namespace Papers.«arxiv-2406.00161»`.
-/

@[expose] public section

namespace Papers.arxiv_2406_00161

open scoped CategoryTheory NNReal ENNReal MeasureTheory BigOperators
open MeasureTheory MeasureTheory.Measure Set Filter Topology Function

section PartitionHelpers

/-- Telescoping identity $\sum_{i=0}^{n-1} (g(i+1) - g(i)) = g(n) - g(0)$. -/
theorem fin_sum_sub_succ {M : Type*} [AddCommGroup M] (n : ℕ) (g : Fin (n + 1) → M) :
    ∑ i : Fin n, (g i.succ - g i.castSucc) = g ⟨n, Nat.lt_succ_self n⟩ - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hsum : (∑ i : Fin n, (g i.castSucc.succ - g i.castSucc.castSucc)) =
        ∑ i : Fin n, (g i.succ.castSucc - g i.castSucc.castSucc) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.castSucc_succ]
    have h1 : (Fin.last n).castSucc = (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).castSucc := rfl
    have h2 : (Fin.last n).succ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by ext; simp
    rw [hsum, ih (fun i : Fin (n + 1) ↦ g i.castSucc), h1, h2]
    change (g (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).castSucc - g 0) +
      (g ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ -
        g (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).castSucc) =
      g ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ - g 0
    abel

private theorem le_finset_fold_max {α : Type*} (s : Finset α) (b : ℝ) (f : α → ℝ)
    {x : α} (hx : x ∈ s) : f x ≤ s.fold max b f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.notMem_empty x hx)
  | insert y s hy ih =>
    rw [Finset.fold_insert hy]
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact le_max_left _ _
    · exact (ih hxs).trans (le_max_right _ _)

private theorem finset_fold_max_le {α : Type*} (s : Finset α) (b : ℝ) (f : α → ℝ) (C : ℝ)
    (hb : b ≤ C) (hf : ∀ x ∈ s, f x ≤ C) : s.fold max b f ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Finset.fold_empty] using hb
  | insert y s hy ih =>
    rw [Finset.fold_insert hy]
    exact max_le (hf y (Finset.mem_insert_self y s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private theorem abs_sub_le_of_mem_Icc {u v x y : ℝ}
    (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) : |x - y| ≤ v - u :=
  abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

end PartitionHelpers

section RiemannStieltjesDefinitions

/-- A tagged partition of a real interval `[a, b]` (`Section 4.2`). -/
structure TaggedPartition (a b : ℝ) where
  /-- Number of subintervals. -/
  n : ℕ
  /-- Partition nodes `t₀ ≤ t₁ ≤ ... ≤ tₙ`. -/
  pts : Fin (n + 1) → ℝ
  /-- Sample tags `ηᵢ ∈ [tᵢ, tᵢ₊₁]`. -/
  tags : Fin n → ℝ
  /-- Left endpoint condition `t₀ = a`. -/
  left_eq : pts 0 = a
  /-- Right endpoint condition `tₙ = b`. -/
  right_eq : pts ⟨n, Nat.lt_succ_self n⟩ = b
  /-- Monotonicity of partition nodes. -/
  pts_mono : Monotone pts
  /-- Lower tag containment `tᵢ ≤ ηᵢ`. -/
  tag_ge : ∀ i : Fin n, pts i.castSucc ≤ tags i
  /-- Upper tag containment `ηᵢ ≤ tᵢ₊₁`. -/
  tag_le : ∀ i : Fin n, tags i ≤ pts i.succ

namespace TaggedPartition

theorem pts_ge_left {a b : ℝ} (P : TaggedPartition a b) (k : Fin (P.n + 1)) :
    a ≤ P.pts k :=
  calc
    a = P.pts 0 := P.left_eq.symm
    _ ≤ P.pts k := P.pts_mono (Fin.zero_le k)

theorem pts_le_right {a b : ℝ} (P : TaggedPartition a b) (k : Fin (P.n + 1)) :
    P.pts k ≤ b :=
  calc
    P.pts k ≤ P.pts ⟨P.n, Nat.lt_succ_self P.n⟩ := P.pts_mono (Fin.le_last k)
    _ = b := P.right_eq

theorem tag_mem_Icc {a b : ℝ} (P : TaggedPartition a b) (i : Fin P.n) :
    P.tags i ∈ Icc a b :=
  ⟨(P.pts_ge_left i.castSucc).trans (P.tag_ge i),
    (P.tag_le i).trans (P.pts_le_right i.succ)⟩

theorem subinterval_nonneg {a b : ℝ} (P : TaggedPartition a b) (i : Fin P.n) :
    0 ≤ P.pts i.succ - P.pts i.castSucc :=
  sub_nonneg.mpr (P.pts_mono (Nat.le_succ i.1))

theorem mem_iUnion_Ioc {a b x : ℝ} (P : TaggedPartition a b) :
    x ∈ Ioc a b ↔ ∃ i : Fin P.n, x ∈ Ioc (P.pts i.castSucc) (P.pts i.succ) := by
  constructor
  · rintro ⟨hax, hxb⟩
    let S : Finset (Fin (P.n + 1)) := Finset.univ.filter fun k ↦ x ≤ P.pts k
    have hS : S.Nonempty := ⟨⟨P.n, Nat.lt_succ_self P.n⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [P.right_eq]; exact hxb⟩⟩
    let m := S.min' hS
    have hm_mem : m ∈ S := S.min'_mem hS
    have hm_le : x ≤ P.pts m := (Finset.mem_filter.mp hm_mem).2
    have hm0 : m ≠ 0 := by
      intro hm
      rw [hm, P.left_eq] at hm_le
      linarith
    have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hm0)
    let i : Fin P.n := ⟨m.1 - 1, by omega⟩
    have hi_succ : i.succ = m := Fin.ext (Nat.sub_add_cancel hm_pos)
    have hi_lt : i.castSucc < m := Nat.sub_lt hm_pos Nat.one_pos
    have hi_not : i.castSucc ∉ S := fun hmem ↦ (Finset.min'_le S _ hmem).not_gt hi_lt
    have hi_gt : P.pts i.castSucc < x := by
      by_contra hle
      exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)
    exact ⟨i, hi_gt, hi_succ ▸ hm_le⟩
  · rintro ⟨i, h1, h2⟩
    exact ⟨(P.pts_ge_left i.castSucc).trans_lt h1, h2.trans (P.pts_le_right i.succ)⟩

theorem pairwise_disjoint_Ioc {a b : ℝ} (P : TaggedPartition a b) :
    Pairwise (Disjoint on fun i : Fin P.n ↦ Ioc (P.pts i.castSucc) (P.pts i.succ)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Ioc_disjoint_Ioc_of_le (P.pts_mono hlt)
  · exact (Ioc_disjoint_Ioc_of_le (P.pts_mono hgt)).symm

end TaggedPartition

/-- **Section 4.2 (`S(P, f, φ)`)**: The Riemann–Stieltjes sum of `f : ℝ → ℝ` with respect to
`φ : ℝ → ℝ` over a tagged partition `P` of `[a, b]`:
$$S(P, f, \varphi) = \sum_{i=0}^{n-1} f(\eta_i)\,(\varphi(t_{i+1}) - \varphi(t_i)).$$ -/
def riemannStieltjesSum {a b : ℝ} (P : TaggedPartition a b) (f φ : ℝ → ℝ) : ℝ :=
  ∑ i : Fin P.n, f (P.tags i) * (φ (P.pts i.succ) - φ (P.pts i.castSucc))

theorem riemannStieltjesSum_def {a b : ℝ} (P : TaggedPartition a b) (f φ : ℝ → ℝ) :
    riemannStieltjesSum P f φ =
      ∑ i : Fin P.n, f (P.tags i) * (φ (P.pts i.succ) - φ (P.pts i.castSucc)) := rfl

/-- **Section 4.2**: Riemann–Stieltjes sum of the constant function `1` telescopes to
`φ b - φ a` for every partition `P` of `[a, b]`. -/
theorem riemannStieltjesSum_one {a b : ℝ} (P : TaggedPartition a b) (φ : ℝ → ℝ) :
    riemannStieltjesSum P (fun _ ↦ 1) φ = φ b - φ a := by
  simp only [riemannStieltjesSum, one_mul, fin_sum_sub_succ _ (fun i ↦ φ (P.pts i)),
    P.left_eq, P.right_eq]

theorem riemannStieltjesSum_const {a b : ℝ} (P : TaggedPartition a b) (φ : ℝ → ℝ) (c : ℝ) :
    riemannStieltjesSum P (fun _ ↦ c) φ = c * (φ b - φ a) := by
  simp only [riemannStieltjesSum, ← Finset.mul_sum,
    fin_sum_sub_succ _ (fun i ↦ φ (P.pts i)), P.left_eq, P.right_eq]

theorem riemannStieltjesSum_add {a b : ℝ} (P : TaggedPartition a b) (f g φ : ℝ → ℝ) :
    riemannStieltjesSum P (f + g) φ =
      riemannStieltjesSum P f φ + riemannStieltjesSum P g φ := by
  simp only [riemannStieltjesSum, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem riemannStieltjesSum_smul {a b : ℝ} (P : TaggedPartition a b) (c : ℝ) (f φ : ℝ → ℝ) :
    riemannStieltjesSum P (c • f) φ = c * riemannStieltjesSum P f φ := by
  simp only [riemannStieltjesSum, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Mesh norm $\lambda(P) = \max_{0 \le i < n} (t_{i+1} - t_i)$ of a tagged partition `P`
(with default `0` for `n = 0`). -/
def partitionMesh {a b : ℝ} (P : TaggedPartition a b) : ℝ :=
  Finset.univ.fold max 0 fun i : Fin P.n ↦ P.pts i.succ - P.pts i.castSucc

theorem partitionMesh_def {a b : ℝ} (P : TaggedPartition a b) :
    partitionMesh P = Finset.univ.fold max 0 fun i : Fin P.n ↦ P.pts i.succ - P.pts i.castSucc :=
  rfl

theorem subinterval_le_partitionMesh {a b : ℝ} (P : TaggedPartition a b) (i : Fin P.n) :
    P.pts i.succ - P.pts i.castSucc ≤ partitionMesh P :=
  le_finset_fold_max Finset.univ 0
    (fun j : Fin P.n ↦ P.pts j.succ - P.pts j.castSucc) (Finset.mem_univ i)

theorem partitionMesh_nonneg {a b : ℝ} (P : TaggedPartition a b) : 0 ≤ partitionMesh P := by
  rcases Nat.eq_zero_or_pos P.n with hn | hn
  · have hemp : (Finset.univ : Finset (Fin P.n)) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun i _ ↦ Nat.not_lt_zero i.1 (hn ▸ i.2)
    simp [partitionMesh, hemp]
  · exact (P.subinterval_nonneg ⟨0, hn⟩).trans (subinterval_le_partitionMesh P ⟨0, hn⟩)

theorem partitionMesh_le_iff {a b : ℝ} (P : TaggedPartition a b) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : Fin P.n, P.pts i.succ - P.pts i.castSucc ≤ C) :
    partitionMesh P ≤ C :=
  finset_fold_max_le Finset.univ 0 _ C hC fun i _ ↦ h i

/-- Predicate expressing that `I` is the Riemann–Stieltjes integral
$(\mathrm{R\text{-}S})\int_a^b f(x) \, d\varphi(x) = \lim_{\lambda(P) \to 0} S(P, f, \varphi)$
(`Section 4.2`). -/
def HasRiemannStieltjesIntegral (f φ : ℝ → ℝ) (a b I : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ P : TaggedPartition a b, partitionMesh P < δ → |riemannStieltjesSum P f φ - I| < ε

theorem hasRiemannStieltjesIntegral_iff (f φ : ℝ → ℝ) (a b I : ℝ) :
    HasRiemannStieltjesIntegral f φ a b I ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ P : TaggedPartition a b, partitionMesh P < δ → |riemannStieltjesSum P f φ - I| < ε :=
  Iff.rfl

theorem hasRiemannStieltjesIntegral_congr {f₁ f₂ φ₁ φ₂ : ℝ → ℝ} {a b I : ℝ}
    (hf : ∀ x ∈ Icc a b, f₁ x = f₂ x) (hφ : ∀ x ∈ Icc a b, φ₁ x = φ₂ x) :
    HasRiemannStieltjesIntegral f₁ φ₁ a b I ↔ HasRiemannStieltjesIntegral f₂ φ₂ a b I := by
  have hsum : ∀ P : TaggedPartition a b,
      riemannStieltjesSum P f₁ φ₁ = riemannStieltjesSum P f₂ φ₂ := fun P ↦
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hf _ (P.tag_mem_Icc i), hφ _ ⟨P.pts_ge_left i.succ, P.pts_le_right i.succ⟩,
        hφ _ ⟨P.pts_ge_left i.castSucc, P.pts_le_right i.castSucc⟩]
  simp only [HasRiemannStieltjesIntegral, hsum]

/-- Uniform partition of `[a, b]` (`a ≤ b`) into `N` equal subintervals with left-endpoint tags. -/
noncomputable def uniformPartition (a b : ℝ) (hab : a ≤ b) (N : ℕ) (hN : 0 < N) :
    TaggedPartition a b where
  n := N
  pts i := a + (i.1 : ℝ) / (N : ℝ) * (b - a)
  tags i := a + (i.1 : ℝ) / (N : ℝ) * (b - a)
  left_eq := by simp
  right_eq := by simp [div_self (Nat.cast_ne_zero.mpr hN.ne' : (N : ℝ) ≠ 0)]
  pts_mono _ _ hij := add_le_add_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg N)) (sub_nonneg.mpr hab)) a
  tag_ge _ := le_rfl
  tag_le i := add_le_add_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i.1)) (Nat.cast_nonneg N))
    (sub_nonneg.mpr hab)) a

theorem uniformPartition_pts {a b : ℝ} (hab : a ≤ b) (N : ℕ) (hN : 0 < N)
    (i : Fin (N + 1)) :
    (uniformPartition a b hab N hN).pts i = a + (i.1 : ℝ) / (N : ℝ) * (b - a) := rfl

theorem uniformPartition_subinterval {a b : ℝ} (hab : a ≤ b) (N : ℕ) (hN : 0 < N)
    (i : Fin N) :
    (uniformPartition a b hab N hN).pts i.succ -
      (uniformPartition a b hab N hN).pts i.castSucc = (b - a) / (N : ℝ) := by
  simp only [uniformPartition, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

theorem partitionMesh_uniformPartition {a b : ℝ} (hab : a ≤ b) (N : ℕ) (hN : 0 < N) :
    partitionMesh (uniformPartition a b hab N hN) ≤ (b - a) / (N : ℝ) :=
  partitionMesh_le_iff _ (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N))
    fun i ↦ (uniformPartition_subinterval hab N hN i).le

theorem hasRiemannStieltjesIntegral_unique {f φ : ℝ → ℝ} {a b v₁ v₂ : ℝ} (hab : a ≤ b)
    (h₁ : HasRiemannStieltjesIntegral f φ a b v₁)
    (h₂ : HasRiemannStieltjesIntegral f φ a b v₂) : v₁ = v₂ := by
  by_contra hne
  let ε := |v₁ - v₂| / 2
  have hε : 0 < ε := half_pos (abs_sub_pos.mpr hne)
  obtain ⟨δ₁, hδ₁, hp₁⟩ := h₁ ε hε
  obtain ⟨δ₂, hδ₂, hp₂⟩ := h₂ ε hε
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero] at hN
    linarith [div_nonneg (sub_nonneg.mpr hab) hδ.le]
  let P := uniformPartition a b hab N hN_pos
  have hlt_ba : b - a < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  have hmesh : partitionMesh P < δ :=
    (partitionMesh_uniformPartition hab N hN_pos).trans_lt
      ((div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr (by linarith))
  have hs₁ := hp₁ P (hmesh.trans_le (min_le_left δ₁ δ₂))
  have hs₂ := hp₂ P (hmesh.trans_le (min_le_right δ₁ δ₂))
  have htri : |v₁ - v₂| ≤ |riemannStieltjesSum P f φ - v₁| + |riemannStieltjesSum P f φ - v₂| := by
    rw [abs_sub_comm (riemannStieltjesSum P f φ) v₁]
    exact (congrArg abs (by ring : v₁ - v₂ =
      (v₁ - riemannStieltjesSum P f φ) + (riemannStieltjesSum P f φ - v₂))).trans_le
      (abs_add_le _ _)
  dsimp [ε] at hs₁ hs₂
  linarith

theorem hasRiemannStieltjesIntegral_const (φ : ℝ → ℝ) (a b c : ℝ) :
    HasRiemannStieltjesIntegral (fun _ ↦ c) φ a b (c * (φ b - φ a)) :=
  fun ε hε ↦ ⟨1, zero_lt_one, fun P _ ↦ by simpa [riemannStieltjesSum_const] using hε⟩

theorem hasRiemannStieltjesIntegral_add {f g φ : ℝ → ℝ} {a b I₁ I₂ : ℝ}
    (hf : HasRiemannStieltjesIntegral f φ a b I₁)
    (hg : HasRiemannStieltjesIntegral g φ a b I₂) :
    HasRiemannStieltjesIntegral (f + g) φ a b (I₁ + I₂) := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hp₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hp₂⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P hmesh ↦ ?_⟩
  rw [riemannStieltjesSum_add]
  have htri : |(riemannStieltjesSum P f φ + riemannStieltjesSum P g φ) - (I₁ + I₂)| ≤
      |riemannStieltjesSum P f φ - I₁| + |riemannStieltjesSum P g φ - I₂| :=
    (congrArg abs (by ring)).trans_le (abs_add_le _ _)
  linarith [hp₁ P (hmesh.trans_le (min_le_left _ _)), hp₂ P (hmesh.trans_le (min_le_right _ _))]

theorem hasRiemannStieltjesIntegral_smul {f φ : ℝ → ℝ} {a b I : ℝ}
    (hf : HasRiemannStieltjesIntegral f φ a b I) (c : ℝ) :
    HasRiemannStieltjesIntegral (c • f) φ a b (c * I) := by
  intro ε hε
  obtain ⟨δ, hδ, hp⟩ := hf (ε / (|c| + 1)) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun P hmesh ↦ ?_⟩
  rw [riemannStieltjesSum_smul, ← mul_sub, abs_mul]
  calc
    |c| * |riemannStieltjesSum P f φ - I|
        ≤ (|c| + 1) * |riemannStieltjesSum P f φ - I| :=
          mul_le_mul_of_nonneg_right (lt_add_one |c|).le (abs_nonneg _)
    _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_left (hp P hmesh) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

end RiemannStieltjesDefinitions

section StrictMonoPartitions

/-- A strictly increasing tagged partition $a = t_0 < t_1 < \dots < t_n = b$ of `[a, b]`
(`Section 4.2`, `main.tex` line 1355). -/
structure StrictMonoTaggedPartition (a b : ℝ) where
  /-- Number of non-degenerate subintervals. -/
  n : ℕ
  /-- Strictly increasing partition nodes `t₀ < t₁ < ... < tₙ`. -/
  pts : Fin (n + 1) → ℝ
  /-- Sample tags `ηᵢ ∈ [tᵢ, tᵢ₊₁]`. -/
  tags : Fin n → ℝ
  /-- Left endpoint condition `t₀ = a`. -/
  left_eq : pts 0 = a
  /-- Right endpoint condition `tₙ = b`. -/
  right_eq : pts ⟨n, Nat.lt_succ_self n⟩ = b
  /-- Strict monotonicity of partition nodes. -/
  pts_strictMono : StrictMono pts
  /-- Lower tag containment `tᵢ ≤ ηᵢ`. -/
  tag_ge : ∀ i : Fin n, pts i.castSucc ≤ tags i
  /-- Upper tag containment `ηᵢ ≤ tᵢ₊₁`. -/
  tag_le : ∀ i : Fin n, tags i ≤ pts i.succ

namespace StrictMonoTaggedPartition

/-- Forgets strict monotonicity to obtain a `TaggedPartition a b`. -/
def toTaggedPartition {a b : ℝ} (P : StrictMonoTaggedPartition a b) : TaggedPartition a b where
  n := P.n
  pts := P.pts
  tags := P.tags
  left_eq := P.left_eq
  right_eq := P.right_eq
  pts_mono := P.pts_strictMono.monotone
  tag_ge := P.tag_ge
  tag_le := P.tag_le

end StrictMonoTaggedPartition

/-- Riemann–Stieltjes sum over a strictly monotone tagged partition `P` (`main.tex` line 1356). -/
def strictRiemannStieltjesSum {a b : ℝ} (P : StrictMonoTaggedPartition a b)
    (f φ : ℝ → ℝ) : ℝ :=
  riemannStieltjesSum P.toTaggedPartition f φ

/-- Mesh norm $\lambda(P)$ of a strictly monotone tagged partition `P` (`main.tex` line 1360). -/
def strictPartitionMesh {a b : ℝ} (P : StrictMonoTaggedPartition a b) : ℝ :=
  partitionMesh P.toTaggedPartition

/-- Riemann–Stieltjes convergence defined over strictly monotone partitions
$a = t_0 < t_1 < \dots < t_n = b$ (`main.tex` lines 1355–1360). -/
def HasStrictRiemannStieltjesIntegral (f φ : ℝ → ℝ) (a b I : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ P : StrictMonoTaggedPartition a b,
      strictPartitionMesh P < δ → |strictRiemannStieltjesSum P f φ - I| < ε

private noncomputable def collapseTaggedPartition {a b : ℝ} (hab : a < b)
    (P : TaggedPartition a b) :
    { Q : StrictMonoTaggedPartition a b //
      ∃ idx : Fin Q.n → Fin P.n,
        Injective idx ∧
        (∀ j : Fin Q.n,
          Q.pts j.castSucc = P.pts (idx j).castSucc ∧
          Q.pts j.succ = P.pts (idx j).succ ∧
          Q.tags j = P.tags (idx j)) ∧
        (∀ i : Fin P.n, i ∉ range idx → P.pts i.castSucc = P.pts i.succ) } := by
  classical
  let S : Finset ℝ := Finset.univ.image P.pts
  have haS : a ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, P.left_eq⟩
  have hbS : b ∈ S := Finset.mem_image.mpr
    ⟨⟨P.n, Nat.lt_succ_self P.n⟩, Finset.mem_univ _, P.right_eq⟩
  have hS_card_gt : 1 < S.card := Finset.one_lt_card.mpr ⟨a, haS, b, hbS, hab.ne⟩
  let m : ℕ := S.card - 1
  have hm_eq : m + 1 = S.card := Nat.sub_add_cancel hS_card_gt.le
  let e : Fin (m + 1) ↪o ℝ := S.orderEmbOfFin hm_eq.symm
  have he_range : Set.range e = (S : Set ℝ) := Finset.range_orderEmbOfFin S hm_eq.symm
  have he_mem_S : ∀ k : Fin (m + 1), e k ∈ S := fun k ↦
    Finset.mem_coe.mp (he_range ▸ mem_range_self k)
  have he_left : e 0 = a := by
    have ha_range : a ∈ Set.range e := he_range.symm ▸ Finset.mem_coe.mpr haS
    rcases ha_range with ⟨k₀, hk₀⟩
    have h0_le : e 0 ≤ a := hk₀ ▸ e.monotone (Fin.zero_le k₀)
    rcases Finset.mem_image.mp (he_mem_S 0) with ⟨r, _, hr⟩
    exact le_antisymm h0_le (hr ▸ P.pts_ge_left r)
  have he_right : e ⟨m, Nat.lt_succ_self m⟩ = b := by
    have hb_range : b ∈ Set.range e := he_range.symm ▸ Finset.mem_coe.mpr hbS
    rcases hb_range with ⟨k₁, hk₁⟩
    have h_le_m : b ≤ e ⟨m, Nat.lt_succ_self m⟩ :=
      hk₁ ▸ e.monotone (Fin.le_last k₁)
    rcases Finset.mem_image.mp (he_mem_S ⟨m, Nat.lt_succ_self m⟩) with ⟨r, _, hr⟩
    exact le_antisymm (hr ▸ P.pts_le_right r) h_le_m
  let T : Fin m → Finset (Fin (P.n + 1)) := fun j ↦
    Finset.univ.filter fun k : Fin (P.n + 1) ↦ e j.castSucc < P.pts k
  have hT_ne : ∀ j : Fin m, (T j).Nonempty := fun j ↦ by
    refine ⟨⟨P.n, Nat.lt_succ_self P.n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [P.right_eq, ← he_right]
    exact e.strictMono (show j.castSucc < ⟨m, Nat.lt_succ_self m⟩ from j.2)
  let u : Fin m → Fin (P.n + 1) := fun j ↦ (T j).min' (hT_ne j)
  have hu_pos : ∀ j : Fin m, 0 < (u j).1 := fun j ↦ by
    have hu_mem : u j ∈ T j := Finset.min'_mem (T j) (hT_ne j)
    have hu_lt : e j.castSucc < P.pts (u j) := (Finset.mem_filter.mp hu_mem).2
    have hu_ne : u j ≠ 0 := by
      intro h0
      rw [h0, P.left_eq, ← he_left] at hu_lt
      exact (e.monotone (Fin.zero_le j.castSucc)).not_gt hu_lt
    exact Nat.pos_of_ne_zero (Fin.val_ne_of_ne hu_ne)
  let idx : Fin m → Fin P.n := fun j ↦ ⟨(u j).1 - 1, by
    have := (u j).2
    have := hu_pos j
    omega⟩
  have hidx_succ : ∀ j : Fin m, (idx j).succ = u j :=
    fun j ↦ Fin.ext (Nat.sub_add_cancel (hu_pos j))
  have hidx_cast_eq : ∀ j : Fin m, P.pts (idx j).castSucc = e j.castSucc := fun j ↦ by
    have hnot : (idx j).castSucc ∉ T j :=
      fun hmem ↦ (Finset.min'_le (T j) _ hmem).not_gt (Nat.sub_lt (hu_pos j) Nat.one_pos)
    have hle : P.pts (idx j).castSucc ≤ e j.castSucc :=
      not_lt.mp fun hgt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    rcases Finset.mem_image.mp (he_mem_S j.castSucc) with ⟨r, _, hr⟩
    have hu_lt : P.pts r < P.pts (idx j).succ := by
      rw [hr, hidx_succ]
      exact (Finset.mem_filter.mp (Finset.min'_mem (T j) (hT_ne j))).2
    have hr_le : r ≤ (idx j).castSucc := Nat.lt_succ_iff.mp
      (not_le.mp fun hle_r ↦ hu_lt.not_ge (P.pts_mono hle_r))
    exact le_antisymm hle (hr ▸ P.pts_mono hr_le)
  have hidx_succ_eq : ∀ j : Fin m, P.pts (idx j).succ = e j.succ := fun j ↦ by
    have hsucc_mem : P.pts (idx j).succ ∈ Set.range e :=
      he_range.symm ▸
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(idx j).succ, Finset.mem_univ _, rfl⟩)
    rcases hsucc_mem with ⟨q, hq⟩
    have hu_gt : e j.castSucc < e q := by
      rw [hq, hidx_succ]
      exact (Finset.mem_filter.mp (Finset.min'_mem (T j) (hT_ne j))).2
    have h1 : e j.succ ≤ P.pts (idx j).succ :=
      hq ▸ e.monotone (Nat.succ_le_of_lt (e.lt_iff_lt.mp hu_gt))
    rcases Finset.mem_image.mp (he_mem_S j.succ) with ⟨s, _, hs⟩
    have hlt_s : P.pts (idx j).castSucc < P.pts s := by
      rw [hidx_cast_eq, hs]
      exact e.strictMono (Nat.lt_succ_self j.1)
    have hs_ge : (idx j).succ ≤ s := Nat.succ_le_of_lt
      (not_le.mp fun hle_s ↦ hlt_s.not_ge (P.pts_mono hle_s))
    exact le_antisymm (hs ▸ P.pts_mono hs_ge) h1
  let Q : StrictMonoTaggedPartition a b :=
    { n := m, pts := e, tags := fun j ↦ P.tags (idx j), left_eq := he_left, right_eq := he_right,
      pts_strictMono := e.strictMono,
      tag_ge := fun j ↦ by rw [← hidx_cast_eq j]; exact P.tag_ge (idx j),
      tag_le := fun j ↦ by rw [← hidx_succ_eq j]; exact P.tag_le (idx j) }
  refine ⟨Q, idx, fun j₁ j₂ hjeq ↦ ?_, fun j ↦ ⟨(hidx_cast_eq j).symm,
      (hidx_succ_eq j).symm, rfl⟩, fun i hi ↦ ?_⟩
  · exact Fin.castSucc_inj.mp (e.injective
      (by rw [← hidx_cast_eq j₁, ← hidx_cast_eq j₂, hjeq]))
  · by_contra hne
    have hlt : P.pts i.castSucc < P.pts i.succ := lt_of_le_of_ne (P.pts_mono (Nat.le_succ i.1)) hne
    have hi_mem : P.pts i.castSucc ∈ Set.range e :=
      he_range.symm ▸
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, rfl⟩)
    rcases hi_mem with ⟨q₀, hq₀⟩
    have hq₀_lt : q₀.1 < m := by
      have hlt_m : e q₀ < e ⟨m, Nat.lt_succ_self m⟩ := by
        rw [hq₀, he_right]; exact hlt.trans_le (P.pts_le_right i.succ)
      exact e.lt_iff_lt.mp hlt_m
    let j : Fin m := ⟨q₀.1, hq₀_lt⟩
    have hq₀_eq : q₀ = j.castSucc := Fin.ext rfl
    have h1 : P.pts (idx j).castSucc < P.pts i.succ := by
      rw [hidx_cast_eq j, ← hq₀_eq, hq₀]; exact hlt
    have h2 : P.pts i.castSucc < P.pts (idx j).succ := by
      rw [← hq₀, hq₀_eq, hidx_succ_eq j]; exact e.strictMono (Nat.lt_succ_self j.1)
    have hle1 : (idx j).1 ≤ i.1 := Nat.lt_succ_iff.mp
      (not_le.mp fun hnot ↦ h1.not_ge (P.pts_mono hnot))
    have hle2 : i.1 ≤ (idx j).1 := Nat.lt_succ_iff.mp
      (not_le.mp fun hnot ↦ h2.not_ge (P.pts_mono hnot))
    exact hi ⟨j, Fin.ext (le_antisymm hle1 hle2)⟩

/-- **Section 4.2 Equivalence**: For any interval `[a, b]` with `a < b`, convergence of
Riemann–Stieltjes sums over all monotone tagged partitions is equivalent to convergence over
strictly increasing tagged partitions $a = t_0 < t_1 < \dots < t_n = b$ (`main.tex` lines
1355–1360). -/
theorem hasRiemannStieltjesIntegral_iff_strictMono {a b I : ℝ} (hab : a < b) (f φ : ℝ → ℝ) :
    HasRiemannStieltjesIntegral f φ a b I ↔ HasStrictRiemannStieltjesIntegral f φ a b I := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hP⟩ := h ε hε
    exact ⟨δ, hδ, fun P hmesh ↦ hP P.toTaggedPartition hmesh⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hQ⟩ := h ε hε
    refine ⟨δ, hδ, fun P hmesh ↦ ?_⟩
    obtain ⟨Q, idx, hinj, hmatch, hflat⟩ := collapseTaggedPartition hab P
    have hmeshQ : strictPartitionMesh Q < δ := by
      refine (partitionMesh_le_iff Q.toTaggedPartition (partitionMesh_nonneg P) ?_).trans_lt hmesh
      intro (j : Fin Q.n)
      change Q.pts j.succ - Q.pts j.castSucc ≤ partitionMesh P
      rw [(hmatch j).1, (hmatch j).2.1]
      exact subinterval_le_partitionMesh P (idx j)
    have hsumQ : strictRiemannStieltjesSum Q f φ = riemannStieltjesSum P f φ := by
      have hterm : ∀ j : Fin Q.n,
          f (Q.tags j) * (φ (Q.pts j.succ) - φ (Q.pts j.castSucc)) =
            f (P.tags (idx j)) * (φ (P.pts (idx j).succ) - φ (P.pts (idx j).castSucc)) :=
        fun j ↦ by rw [(hmatch j).1, (hmatch j).2.1, (hmatch j).2.2]
      change (∑ j : Fin Q.n, f (Q.tags j) * (φ (Q.pts j.succ) - φ (Q.pts j.castSucc))) =
        ∑ i : Fin P.n, f (P.tags i) * (φ (P.pts i.succ) - φ (P.pts i.castSucc))
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j,
        ← Finset.sum_image (f := fun i : Fin P.n ↦
          f (P.tags i) * (φ (P.pts i.succ) - φ (P.pts i.castSucc))) (g := idx)
          (fun j₁ _ j₂ _ heq ↦ hinj heq)]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hi_not : i ∉ range idx := fun ⟨j, hj⟩ ↦
        hi (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
      rw [hflat i hi_not, sub_self, mul_zero]
    rw [← hsumQ]
    exact hQ Q hmeshQ

end StrictMonoPartitions

section ConvergenceTheorems

/-- For any monotone right-continuous function `φ : StieltjesFunction ℝ` and any continuous
function `f` on `[a, b]` (`a ≤ b`), the Riemann–Stieltjes integral
$(\mathrm{R\text{-}S})\int_a^b f(x)\,d\varphi(x)$ converges to the Lebesgue–Stieltjes integral
$\int_{(a, b]} f(x)\,d\varphi(x)$. -/
theorem hasRiemannStieltjesIntegral_stieltjesFunction (φ : StieltjesFunction ℝ)
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    HasRiemannStieltjesIntegral f φ a b (∫ x in Ioc a b, f x ∂φ.measure) := by
  intro ε hε
  let M : ℝ := φ b - φ a + 1
  have hφ_nonneg : 0 ≤ φ b - φ a := sub_nonneg.mpr (φ.mono hab)
  have hM : 0 < M := by dsimp [M]; linarith
  let η : ℝ := ε / (2 * M)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
  refine ⟨δ, hδ, fun P hmesh ↦ ?_⟩
  let J : Fin P.n → Set ℝ := fun i ↦ Ioc (P.pts i.castSucc) (P.pts i.succ)
  let g : ℝ → ℝ := fun x ↦ ∑ i : Fin P.n, (J i).indicator (fun _ ↦ f (P.tags i)) x
  let μ : Measure ℝ := φ.measure.restrict (Ioc a b)
  have hJ_sub : ∀ i : Fin P.n, J i ⊆ Ioc a b := fun i x hx ↦ (P.mem_iUnion_Ioc).mpr ⟨i, hx⟩
  have hμ_meas : φ.measure (Ioc a b) = ENNReal.ofReal (φ b - φ a) := φ.measure_Ioc a b
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, hμ_meas]; exact ENNReal.ofReal_lt_top⟩
  have hg_int : Integrable g μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_const (f (P.tags i))).indicator measurableSet_Ioc
  have hg_val : ∫ x, g x ∂μ = riemannStieltjesSum P f φ := by
    rw [integral_finsetSum Finset.univ fun i _ ↦
      (integrable_const (f (P.tags i))).indicator measurableSet_Ioc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator_const _ measurableSet_Ioc, Measure.real,
      Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left (hJ_sub i),
      φ.measure_Ioc, ENNReal.toReal_ofReal
        (sub_nonneg.mpr (φ.mono (P.pts_mono (Nat.le_succ i.1)))), smul_eq_mul, mul_comm]
  have hf_int : Integrable f μ := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdiff_ae : ∀ᵐ x ∂μ, ‖g x - f x‖ ≤ η := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    obtain ⟨i, hxi⟩ := (P.mem_iUnion_Ioc).mp hx
    have hgx : g x = f (P.tags i) := by
      dsimp only [g]
      rw [Finset.sum_eq_single i]
      · exact indicator_of_mem hxi _
      · intro j _ hji
        exact indicator_of_notMem
          (fun hxj ↦ Set.disjoint_left.mp (P.pairwise_disjoint_Ioc hji) hxj hxi) _
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ i))
    rw [hgx, Real.norm_eq_abs]
    refine (hδ_unif (P.tags i) (P.tag_mem_Icc i) x (Ioc_subset_Icc_self hx) ?_).le
    rw [Real.dist_eq]
    exact (abs_sub_le_of_mem_Icc ⟨P.tag_ge i, P.tag_le i⟩ ⟨hxi.1.le, hxi.2⟩).trans_lt
      ((subinterval_le_partitionMesh P i).trans_lt hmesh)
  have hnorm_le : ‖∫ x, (g x - f x) ∂μ‖ ≤ (φ b - φ a) * η := by
    calc
      ‖∫ x, (g x - f x) ∂μ‖ ≤ ∫ x, ‖g x - f x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, η ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (integrable_const η) hdiff_ae
      _ = (φ b - φ a) * η := by
        rw [integral_const, Measure.real, Measure.restrict_apply_univ, hμ_meas,
          ENNReal.toReal_ofReal hφ_nonneg, smul_eq_mul]
  rw [← hg_val, ← integral_sub hg_int hf_int]
  rw [Real.norm_eq_abs] at hnorm_le
  have hM_lt : (φ b - φ a) * η ≤ M * η :=
    mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hη.le
  have hM_eq : M * η = ε / 2 := by dsimp [η]; field_simp [hM.ne']
  linarith

/-- For any function `φ : ℝ → ℝ` with a continuous non-negative derivative `φ'` on `[a, b]`
(`a ≤ b`) and any continuous function `f` on `[a, b]`, the Riemann–Stieltjes integral
$(\mathrm{R\text{-}S})\int_a^b f(x)\,d\varphi(x)$ converges to the weighted Lebesgue integral
$\int_a^b f(x)\,\varphi'(x)\,dx$. -/
theorem hasRiemannStieltjesIntegral_of_hasDerivAt {φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x)
    (hcont : ContinuousOn φ' (Icc a b))
    (hnonneg : ∀ x ∈ Icc a b, 0 ≤ φ' x)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    HasRiemannStieltjesIntegral f φ a b (∫ x in a..b, f x * φ' x) := by
  intro ε hε
  have hφ'_int : IntervalIntegrable φ' volume a b :=
    (hcont.mono (uIcc_of_le hab).subset).intervalIntegrable
  have hφ_sub : φ b - φ a = ∫ x in a..b, φ' x := by
    rw [← uIcc_of_le hab] at hderiv
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hφ'_int).symm
  have hφ_nonneg : 0 ≤ φ b - φ a := hφ_sub ▸ intervalIntegral.integral_nonneg hab hnonneg
  let M : ℝ := φ b - φ a + 1
  have hM : 0 < M := by dsimp [M]; linarith
  let η : ℝ := ε / (2 * M)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη
  refine ⟨δ, hδ, fun P hmesh ↦ ?_⟩
  have hsub_icc : ∀ i : Fin P.n, uIcc (P.pts i.castSucc) (P.pts i.succ) ⊆ Icc a b := fun i ↦ by
    rw [uIcc_of_le (P.pts_mono (Nat.le_succ i.1))]
    exact Icc_subset_Icc (P.pts_ge_left i.castSucc) (P.pts_le_right i.succ)
  have hint_prod : ∀ i : Fin P.n,
      IntervalIntegrable (fun x ↦ f x * φ' x) volume (P.pts i.castSucc) (P.pts i.succ) :=
    fun i ↦ ((hf.mul hcont).mono (hsub_icc i)).intervalIntegrable
  have hsum_int :
      ∑ i : Fin P.n, ∫ x in P.pts i.castSucc..P.pts i.succ, f x * φ' x =
        ∫ x in a..b, f x * φ' x := by
    let aPts : ℕ → ℝ := fun k ↦ if hk : k ≤ P.n then P.pts ⟨k, Nat.lt_succ_of_le hk⟩ else b
    have ha_cast : ∀ k (hk : k < P.n), aPts k = P.pts (⟨k, hk⟩ : Fin P.n).castSucc :=
      fun k hk ↦ by simp only [aPts, hk.le, ↓reduceDIte]; rfl
    have ha_succ : ∀ k (hk : k < P.n), aPts (k + 1) = P.pts (⟨k, hk⟩ : Fin P.n).succ :=
      fun k hk ↦ by simp only [aPts, Nat.succ_le_of_lt hk, ↓reduceDIte]; rfl
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (f := fun x ↦ f x * φ' x)
      (μ := volume) (a := aPts) (n := P.n) fun k hk ↦ by
        rw [ha_cast k hk, ha_succ k hk]; exact hint_prod ⟨k, hk⟩
    have ha0 : aPts 0 = a := by simp [aPts, P.left_eq]
    have han : aPts P.n = b := by simp [aPts, P.right_eq]
    rw [ha0, han] at hadj
    have hfin : (∑ i : Fin P.n, ∫ x in P.pts i.castSucc..P.pts i.succ, f x * φ' x) =
        ∑ i : Fin P.n, ∫ x in aPts i.1..aPts (i.1 + 1), f x * φ' x :=
      Finset.sum_congr rfl fun i _ ↦ by rw [ha_cast i.1 i.2, ha_succ i.1 i.2]
    rw [hfin, Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in aPts k..aPts (k + 1), f x * φ' x), hadj]
  have hterm : ∀ i : Fin P.n,
      |f (P.tags i) * (φ (P.pts i.succ) - φ (P.pts i.castSucc)) -
        ∫ x in P.pts i.castSucc..P.pts i.succ, f x * φ' x| ≤
        η * (φ (P.pts i.succ) - φ (P.pts i.castSucc)) := by
    intro i
    have hle_i : P.pts i.castSucc ≤ P.pts i.succ := P.pts_mono (Nat.le_succ i.1)
    have hφ_i : φ (P.pts i.succ) - φ (P.pts i.castSucc) =
        ∫ x in P.pts i.castSucc..P.pts i.succ, φ' x :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hderiv x (hsub_icc i hx)) (hcont.mono (hsub_icc i)).intervalIntegrable).symm
    have hconst_i : f (P.tags i) * (φ (P.pts i.succ) - φ (P.pts i.castSucc)) =
        ∫ x in P.pts i.castSucc..P.pts i.succ, f (P.tags i) * φ' x := by
      rw [hφ_i, intervalIntegral.integral_const_mul]
    have hint_const_i : IntervalIntegrable (fun x ↦ f (P.tags i) * φ' x)
        volume (P.pts i.castSucc) (P.pts i.succ) :=
      ((hcont.mono (hsub_icc i)).intervalIntegrable).const_mul _
    rw [hconst_i, ← intervalIntegral.integral_sub hint_const_i (hint_prod i)]
    have habs_le := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun x ↦ f (P.tags i) * φ' x - f x * φ' x) hle_i
    have hmono_i : ∫ x in P.pts i.castSucc..P.pts i.succ,
        ‖f (P.tags i) * φ' x - f x * φ' x‖ ≤
        ∫ x in P.pts i.castSucc..P.pts i.succ, η * φ' x := by
      refine intervalIntegral.integral_mono_on hle_i (hint_const_i.sub (hint_prod i)).norm
        ((hcont.mono (hsub_icc i)).intervalIntegrable.const_mul η) fun x hx ↦ ?_
      have hx_ab : x ∈ Icc a b := hsub_icc i (by rwa [uIcc_of_le hle_i])
      have hφ'_nn : 0 ≤ φ' x := hnonneg x hx_ab
      have hdist : dist (P.tags i) x < δ := by
        rw [Real.dist_eq]
        exact (abs_sub_le_of_mem_Icc ⟨P.tag_ge i, P.tag_le i⟩ hx).trans_lt
          ((subinterval_le_partitionMesh P i).trans_lt hmesh)
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg hφ'_nn]
      exact mul_le_mul_of_nonneg_right
        ((hδ_unif (P.tags i) (P.tag_mem_Icc i) x hx_ab hdist).le) hφ'_nn
    rw [Real.norm_eq_abs] at habs_le
    rw [intervalIntegral.integral_const_mul, ← hφ_i] at hmono_i
    exact habs_le.trans hmono_i
  have hsum_diff : |riemannStieltjesSum P f φ - ∫ x in a..b, f x * φ' x| ≤
      η * (φ b - φ a) := by
    rw [riemannStieltjesSum, ← hsum_int, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_)
    rw [← Finset.mul_sum, fin_sum_sub_succ _ (fun i ↦ φ (P.pts i)), P.left_eq, P.right_eq]
  have hM_lt : η * (φ b - φ a) ≤ η * M :=
    mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) hη.le
  have hM_eq : η * M = ε / 2 := by dsimp [η]; field_simp [hM.ne']
  linarith

end ConvergenceTheorems

end Papers.arxiv_2406_00161
