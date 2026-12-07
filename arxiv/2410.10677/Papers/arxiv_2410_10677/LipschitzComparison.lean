module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn and Arindam Mandal,
   "A generalization of Lipschitz mappings", arXiv:2410.10677 (v2),
   https://arxiv.org/abs/2410.10677v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.LipschitzFree.LipZero
public import Papers.arxiv_2410_10677.ContinuousExtBounded
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Lipschitz Inclusions, Norm Non-Equivalence, and Sequence Space Examples

Formalization of Remark 3.7, Remark 3.8, and Example 3.9 from Section 3 of Anil Kumar Karn and
Arindam Mandal, *A generalization of Lipschitz mappings*, `arXiv:2410.10677v2` (`merge.tex`, lines
369–393): the contractive inclusion $\mathrm{Lip}_0(M, Y) \hookrightarrow E_c(M, Y)$, the
isometric embeddings $L(X, Y) \hookrightarrow \mathrm{Lip}_0(X, Y) \hookrightarrow E_c(X, Y)$,
non-equivalence of $\mathrm{Lip}(\cdot)$ and $\|\cdot\|_e$ on $[0, 1]$ with proper closure via
the Banach Open-Mapping Theorem, and the sequence-space characterization of
$E(\{1/n : n \ge 1\} \cup \{0\}, \mathbb{R})$. All results hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_10677.lipZeroToExtBounded`,
  `Papers.arxiv_2410_10677.lipZeroToExtBoundedContMap`: contractive linear inclusion
  $\mathrm{Lip}_0(M, Y) \hookrightarrow E_c(M, Y) \subseteq E(M, Y)$.
* `Papers.arxiv_2410_10677.clmToLipZero`, `Papers.arxiv_2410_10677.clmToExtBounded`,
  `Papers.arxiv_2410_10677.norm_clmToLipZero_eq_norm_clmToExtBounded`: isometric embeddings
  $L(X, Y) \hookrightarrow \mathrm{Lip}_0(X, Y) \hookrightarrow E_c(X, Y)$.
* `Papers.arxiv_2410_10677.powLipZero`,
  `Papers.arxiv_2410_10677.not_exists_norm_le_mul_norm_lipZeroToExtBounded`,
  `Papers.arxiv_2410_10677.range_lipZeroToExtBounded_ssubset_closure_Icc01`: non-equivalence of
  $\mathrm{Lip}(\cdot)$ and $\|\cdot\|_e$ on $[0, 1]$ and properness of the closure.
* `Papers.arxiv_2410_10677.harmonicZeroSet`, `Papers.arxiv_2410_10677.harmonicSeqSubmodule`,
  `Papers.arxiv_2410_10677.harmonicSeqLinearEquiv`,
  `Papers.arxiv_2410_10677.range_seqOfHarmonic`: identification of
  $E(\{1/n : n \ge 1\} \cup \{0\}, \mathbb{R})$ with $\{(x_n) \in c_0 : |x_n| \le k / n\}$.

## Source correspondence

* Remark 3.7 (`\label{rem3.7}`, `merge.tex`, lines 369–379): `lipZero_isExtBounded` through
  `clmToExtBounded_comp_smul`.
* Remark 3.8 (`\label{rem1.6}`, `merge.tex`, lines 380–385): `oIcc01` through
  `range_lipZeroToExtBounded_ssubset_closure_Icc01`.
* Example 3.9 (`merge.tex`, lines 386–393): `harmonicZeroSet` through `range_seqOfHarmonic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_10677

open Filter Metric Set
open scoped NNReal Topology

universe u v w

section LipschitzInclusions

variable {M : Type u} [MetricSpace M] {o : M} {o_M : M}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Z : Type w} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Every pointed Lipschitz map `f : LipZeroMap M o Y` is extensively bounded. -/
theorem lipZero_isExtBounded (f : LipZeroMap M o Y) : IsExtBounded o (0 : Y) (f : M → Y) :=
  isExtBounded_iff_exists_nonneg.mpr
    ⟨‖f‖, norm_nonneg f, fun x ↦ by simpa only [dist_zero_right] using f.norm_apply_le x⟩

/-- Canonical contractive continuous linear inclusion
$\mathrm{Lip}_0(M, Y) \hookrightarrow E(M, Y)$. -/
noncomputable def lipZeroToExtBounded :
    LipZeroMap M o Y →L[ℝ] ExtBoundedMap M o Y (0 : Y) :=
  LinearMap.mkContinuous
    ({ toFun := fun f ↦ ⟨(f : M → Y), lipZero_isExtBounded f⟩
       map_add' := fun _ _ ↦ by ext x; rfl
       map_smul' := fun _ _ ↦ by ext x; rfl } :
      LipZeroMap M o Y →ₗ[ℝ] ExtBoundedMap M o Y (0 : Y))
    1
    (fun f ↦ by
      rw [one_mul]
      exact (ExtBoundedMap.norm_le_iff (norm_nonneg f)).mpr f.norm_apply_le)

@[simp] lemma coe_lipZeroToExtBounded (f : LipZeroMap M o Y) :
    ((lipZeroToExtBounded f : ExtBoundedMap M o Y (0 : Y)) : M → Y) = f := rfl
@[simp] lemma lipZeroToExtBounded_apply (f : LipZeroMap M o Y) (x : M) :
    lipZeroToExtBounded f x = f x := rfl

/-- `lipZeroToExtBounded` is injective. -/
theorem lipZeroToExtBounded_injective :
    Function.Injective
      (lipZeroToExtBounded : LipZeroMap M o Y →L[ℝ] ExtBoundedMap M o Y (0 : Y)) :=
  fun _ _ h ↦ LipZeroMap.ext fun x ↦ DFunLike.congr_fun h x

/-- The operator norm of `lipZeroToExtBounded` is at most `1`. -/
theorem norm_lipZeroToExtBounded_op_le :
    ‖(lipZeroToExtBounded : LipZeroMap M o Y →L[ℝ] ExtBoundedMap M o Y (0 : Y))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise norm contraction `‖lipZeroToExtBounded f‖ ≤ ‖f‖` (`‖f‖_e ≤ Lip(f)`). -/
theorem norm_lipZeroToExtBounded_le (f : LipZeroMap M o Y) :
    ‖lipZeroToExtBounded f‖ ≤ ‖f‖ :=
  (ExtBoundedMap.norm_le_iff (norm_nonneg f)).mpr f.norm_apply_le

/-- Every pointed Lipschitz map lands inside the closed continuous submodule $E_c(M, Y)$. -/
theorem lipZeroToExtBounded_mem_continuousSubmodule (f : LipZeroMap M o Y) :
    lipZeroToExtBounded f ∈ ExtBoundedMap.continuousSubmodule M o Y := f.continuous

/-- Bundled inclusion of `f : LipZeroMap M o Y` into `ExtBoundedContMap M o Y 0`. -/
noncomputable def lipZeroToExtBoundedContMap (f : LipZeroMap M o Y) :
    ExtBoundedContMap M o Y (0 : Y) :=
  ⟨lipZeroToExtBounded f, f.continuous⟩

/-- Canonical linear isometric embedding $L(X, Y) \hookrightarrow \mathrm{Lip}_0(X, Y)$ satisfying
`Lip(T) = ‖T‖`. -/
noncomputable def clmToLipZero : (X →L[ℝ] Y) →ₗᵢ[ℝ] LipZeroMap X (0 : X) Y where
  toFun T := LipZeroMap.mkOfIsLipschitz T T.lipschitzWith.isLipschitz (map_zero T)
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  norm_map' T := by
    let f : LipZeroMap X (0 : X) Y :=
      LipZeroMap.mkOfIsLipschitz T T.lipschitzWith.isLipschitz (map_zero T)
    change ‖f‖ = ‖T‖
    refine le_antisymm ((LipZeroMap.norm_le_iff (norm_nonneg T)).mpr fun x y ↦ ?_) ?_
    · simpa only [f, LipZeroMap.mkOfIsLipschitz_apply, ← map_sub, dist_eq_norm] using
        T.le_opNorm (x - y)
    · refine T.opNorm_le_bound (norm_nonneg f) fun x ↦ ?_
      simpa only [f, LipZeroMap.mkOfIsLipschitz_apply, dist_zero_right] using f.norm_apply_le x

@[simp] lemma coe_clmToLipZero (T : X →L[ℝ] Y) :
    ((clmToLipZero T : LipZeroMap X (0 : X) Y) : X → Y) = T := rfl
@[simp] lemma clmToLipZero_apply (T : X →L[ℝ] Y) (x : X) : clmToLipZero T x = T x := rfl

/-- `Lip(T) = ‖T‖` for every continuous linear operator `T : X →L[ℝ] Y`. -/
theorem norm_clmToLipZero (T : X →L[ℝ] Y) : ‖clmToLipZero T‖ = ‖T‖ :=
  clmToLipZero.norm_map T

/-- Canonical linear isometric embedding $L(X, Y) \hookrightarrow E(X, Y)$ factoring through
`clmToLipZero` and `lipZeroToExtBounded`. -/
noncomputable def clmToExtBounded : (X →L[ℝ] Y) →ₗᵢ[ℝ] ExtBoundedMap X (0 : X) Y (0 : Y) where
  toFun T := lipZeroToExtBounded (clmToLipZero T)
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp
  norm_map' T := by
    refine le_antisymm
      ((norm_lipZeroToExtBounded_le (clmToLipZero T)).trans_eq (norm_clmToLipZero T)) ?_
    refine T.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
    exact (lipZeroToExtBounded (clmToLipZero T)).norm_apply_le_mul_norm x

@[simp] lemma coe_clmToExtBounded (T : X →L[ℝ] Y) :
    ((clmToExtBounded T : ExtBoundedMap X (0 : X) Y (0 : Y)) : X → Y) = T := rfl
@[simp] lemma clmToExtBounded_apply (T : X →L[ℝ] Y) (x : X) : clmToExtBounded T x = T x := rfl

/-- Factorization identity `clmToExtBounded T = lipZeroToExtBounded (clmToLipZero T)`. -/
theorem clmToExtBounded_eq_lipZeroToExtBounded (T : X →L[ℝ] Y) :
    clmToExtBounded T = lipZeroToExtBounded (clmToLipZero T) := rfl

/-- `‖T‖_e = ‖T‖` for every continuous linear operator `T : X →L[ℝ] Y`. -/
theorem norm_clmToExtBounded (T : X →L[ℝ] Y) : ‖clmToExtBounded T‖ = ‖T‖ :=
  clmToExtBounded.norm_map T

/-- Equality `Lip(T) = ‖T‖_e` for every continuous linear operator `T : X →L[ℝ] Y`. -/
theorem norm_clmToLipZero_eq_norm_clmToExtBounded (T : X →L[ℝ] Y) :
    ‖clmToLipZero T‖ = ‖clmToExtBounded T‖ := by
  rw [norm_clmToLipZero, norm_clmToExtBounded]

/-- Every continuous linear operator `T : X →L[ℝ] Y` lands inside
`ExtBoundedMap.continuousSubmodule X 0 Y`. -/
theorem clmToExtBounded_mem_continuousSubmodule (T : X →L[ℝ] Y) :
    clmToExtBounded T ∈ ExtBoundedMap.continuousSubmodule X (0 : X) Y := T.continuous

/-- Left-distributivity of post-composition by `L : Y →L[ℝ] Z` over addition in
`ExtBoundedMap M o_M Y 0`. -/
@[simp] theorem clmToExtBounded_comp_add (L : Y →L[ℝ] Z)
    (f₁ f₂ : ExtBoundedMap M o_M Y (0 : Y)) :
    (clmToExtBounded L).comp (f₁ + f₂) =
      (clmToExtBounded L).comp f₁ + (clmToExtBounded L).comp f₂ := by
  ext x; simp

/-- Left-homogeneity of post-composition by `L : Y →L[ℝ] Z` over scalar multiplication in
`ExtBoundedMap M o_M Y 0`. -/
@[simp] theorem clmToExtBounded_comp_smul (L : Y →L[ℝ] Z) (c : ℝ)
    (f : ExtBoundedMap M o_M Y (0 : Y)) :
    (clmToExtBounded L).comp (c • f) = c • ((clmToExtBounded L).comp f) := by
  ext x; simp

end LipschitzInclusions

section NonEquivalenceAndClosure

/-- Distinguished basepoint `0` of the unit interval `Set.Icc (0 : ℝ) 1`. -/
def oIcc01 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
@[simp] lemma coe_oIcc01 : (oIcc01 : ℝ) = 0 := rfl

private lemma abs_pow_sub_pow_le_on_Icc (n : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |x ^ n - y ^ n| ≤ (n : ℝ) * |x - y| := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hx_abs : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
    have hy_pow : |y ^ m| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hy.1 m)]; exact pow_le_one₀ hy.1 hy.2
    calc |x ^ (m + 1) - y ^ (m + 1)|
      _ = |x * (x ^ m - y ^ m) + (x - y) * y ^ m| := by ring_nf
      _ ≤ |x| * |x ^ m - y ^ m| + |x - y| * |y ^ m| := by
        simpa only [abs_mul] using abs_add_le (x * (x ^ m - y ^ m)) ((x - y) * y ^ m)
      _ ≤ 1 * ((m : ℝ) * |x - y|) + |x - y| * 1 :=
        add_le_add (mul_le_mul hx_abs ih (abs_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_left hy_pow (abs_nonneg _))
      _ = ((m + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring

private lemma mul_pow_pred_sub_le_one_sub_pow :
    ∀ n : ℕ, 1 ≤ n → ∀ y : ℝ, 0 ≤ y → y ≤ 1 → (n : ℝ) * y ^ (n - 1) * (1 - y) ≤ 1 - y ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    intro y hy0 hy1
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
    · simp
    · have hstep := mul_le_mul_of_nonneg_left (ih hm1 y hy0 hy1) hy0
      have hypow : y * y ^ (m - 1) = y ^ m := by
        conv_rhs => rw [← Nat.sub_add_cancel hm1]
        ring
      have hmul : (m : ℝ) * y ^ m * (1 - y) ≤ y * (1 - y ^ m) := by
        calc (m : ℝ) * y ^ m * (1 - y)
          _ = y * ((m : ℝ) * y ^ (m - 1) * (1 - y)) := by rw [← hypow]; ring
          _ ≤ y * (1 - y ^ m) := hstep
      have hpow_le : y ^ m * (1 - y) ≤ 1 - y :=
        mul_le_of_le_one_left (by linarith) (pow_le_one₀ hy0 hy1)
      calc ((m + 1 : ℕ) : ℝ) * y ^ (m + 1 - 1) * (1 - y)
        _ = y ^ m * (1 - y) + (m : ℝ) * y ^ m * (1 - y) := by
          simp only [Nat.add_sub_cancel]; push_cast; ring
        _ ≤ (1 - y) + y * (1 - y ^ m) := add_le_add hpow_le hmul
        _ = 1 - y ^ (m + 1) := by ring

/-- Every monomial `x ↦ (x : ℝ) ^ n` is Lipschitz on `Set.Icc (0 : ℝ) 1`. -/
theorem isLipschitz_pow_Icc (n : ℕ) : IsLipschitz (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ) ^ n) :=
  isLipschitz_iff_exists_real.mpr ⟨(n : ℝ), Nat.cast_nonneg n, fun x y ↦ by
    simpa only [Subtype.dist_eq, Real.dist_eq] using abs_pow_sub_pow_le_on_Icc n x.2 y.2⟩

/-- Monomial witness `x ↦ x ^ n` (`1 ≤ n`) in `LipZeroMap (Set.Icc (0 : ℝ) 1) oIcc01 ℝ`. -/
noncomputable def powLipZero (n : ℕ) (hn : 1 ≤ n) : LipZeroMap (Set.Icc (0 : ℝ) 1) oIcc01 ℝ :=
  LipZeroMap.mkOfIsLipschitz (fun x ↦ (x : ℝ) ^ n) (isLipschitz_pow_Icc n)
    (by simp [zero_pow (Nat.one_le_iff_ne_zero.mp hn)])
@[simp] lemma powLipZero_apply (n : ℕ) (hn : 1 ≤ n) (x : Set.Icc (0 : ℝ) 1) :
    powLipZero n hn x = (x : ℝ) ^ n := rfl

/-- For every `n ≥ 1`, the monomial `powLipZero n hn` has extensively bounded norm `1`. -/
@[simp] theorem norm_lipZeroToExtBounded_powLipZero (n : ℕ) (hn : 1 ≤ n) :
    ‖lipZeroToExtBounded (powLipZero n hn)‖ = 1 := by
  refine le_antisymm ((ExtBoundedMap.norm_le_iff zero_le_one).mpr fun x ↦ ?_) ?_
  · have hx0 : 0 ≤ (x : ℝ) := x.2.1
    have hpow : (x : ℝ) ^ n ≤ (x : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add, pow_one]
      exact mul_le_of_le_one_left hx0 (pow_le_one₀ hx0 x.2.2)
    simpa only [lipZeroToExtBounded_apply, powLipZero_apply, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hx0 n), Subtype.dist_eq, coe_oIcc01, Real.dist_eq, sub_zero,
      abs_of_nonneg hx0, one_mul] using hpow
  · let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
    have hd : 0 < dist x₁ oIcc01 := by simp [x₁, oIcc01, Subtype.dist_eq]
    refine ExtBoundedMap.le_norm_of_mul_dist_le (lipZeroToExtBounded (powLipZero n hn)) hd ?_
    rw [lipZeroToExtBounded_apply, powLipZero_apply]; simp [x₁, oIcc01, Subtype.dist_eq]

/-- For every `n ≥ 1`, the monomial `powLipZero n hn` has Lipschitz norm `n`. -/
@[simp] theorem norm_powLipZero (n : ℕ) (hn : 1 ≤ n) : ‖powLipZero n hn‖ = (n : ℝ) := by
  refine le_antisymm ((LipZeroMap.norm_le_iff (Nat.cast_nonneg n)).mpr fun x y ↦ ?_) ?_
  · simpa only [powLipZero_apply, Real.norm_eq_abs, Subtype.dist_eq, Real.dist_eq] using
      abs_pow_sub_pow_le_on_Icc n x.2 y.2
  · let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
    have hpt : ∀ y : ℝ, 0 ≤ y → y < 1 → (n : ℝ) * y ^ (n - 1) ≤ ‖powLipZero n hn‖ := by
      intro y hy0 hy1
      let y' : Set.Icc (0 : ℝ) 1 := ⟨y, hy0, hy1.le⟩
      have hd_eq : dist x₁ y' = 1 - y := by
        simp only [x₁, y', Subtype.dist_eq, Real.dist_eq]; exact abs_of_pos (by linarith)
      have hval_eq : ‖powLipZero n hn x₁ - powLipZero n hn y'‖ = 1 - y ^ n := by
        simp only [x₁, y', powLipZero_apply, one_pow, Real.norm_eq_abs]
        exact abs_of_nonneg (by linarith [pow_le_one₀ (n := n) hy0 hy1.le])
      have hlip := (powLipZero n hn).norm_sub_apply_le x₁ y'
      rw [hval_eq, hd_eq] at hlip
      exact le_of_mul_le_mul_right
        ((mul_pow_pred_sub_le_one_sub_pow n hn y hy0 hy1.le).trans hlip) (by linarith)
    let u : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 1)
    have hu_tendsto : Tendsto u atTop (𝓝 1) := by
      simpa [u] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hseq_tendsto : Tendsto (fun k ↦ (n : ℝ) * (u k) ^ (n - 1)) atTop (𝓝 (n : ℝ)) := by
      simpa using (hu_tendsto.pow (n - 1)).const_mul (n : ℝ)
    refine le_of_tendsto hseq_tendsto (eventually_atTop.mpr ⟨1, fun k _ ↦ hpt (u k) ?_ ?_⟩)
    · have hle : 1 / ((k : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      linarith
    · have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith

/-- Non-equivalence of `Lip(·)` and `‖·‖_e` on `Set.Icc (0 : ℝ) 1`: there is no constant `C` such
that `‖f‖ ≤ C * ‖lipZeroToExtBounded f‖` for all `f : LipZeroMap (Set.Icc (0 : ℝ) 1) oIcc01 ℝ`. -/
theorem not_exists_norm_le_mul_norm_lipZeroToExtBounded :
    ¬ ∃ C : ℝ, ∀ f : LipZeroMap (Set.Icc (0 : ℝ) 1) oIcc01 ℝ,
      ‖f‖ ≤ C * ‖lipZeroToExtBounded f‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 1)
  have h1_lt : (1 : ℝ) < (n : ℝ) := (le_max_right C 1).trans_lt hn
  have hn1 : 1 ≤ n := by exact_mod_cast h1_lt.le
  have hbound := hC (powLipZero n hn1)
  rw [norm_powLipZero, norm_lipZeroToExtBounded_powLipZero, mul_one] at hbound
  linarith [(le_max_left C 1).trans_lt hn]

/-- For every subset `S` of `LipZeroMap M o Y`, the image of the `Lip`-closure of `S` under
`lipZeroToExtBounded` is contained in the `‖·‖_e`-closure of its image. -/
theorem image_closure_lipZeroToExtBounded_subset {M : Type u} [MetricSpace M] {o : M}
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (S : Set (LipZeroMap M o Y)) :
    lipZeroToExtBounded '' closure S ⊆ closure (lipZeroToExtBounded '' S) :=
  image_closure_subset_closure_image lipZeroToExtBounded.continuous

/-- Inclusion of `Set.range lipZeroToExtBounded` into its `‖·‖_e`-closure inside
`ExtBoundedMap M o Y 0`. -/
theorem range_lipZeroToExtBounded_subset_closure (M : Type u) [MetricSpace M] (o : M)
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Set.range (lipZeroToExtBounded (M := M) (o := o) (Y := Y)) ⊆
      closure (Set.range (lipZeroToExtBounded (M := M) (o := o) (Y := Y))) := subset_closure

/-- Banach Open-Mapping criterion: whenever `Y` is complete and `Lip(·)` is not bounded by a
multiple of `‖·‖_e` on `LipZeroMap M o Y`, the image of `LipZeroMap M o Y` is a proper subset of
its `‖·‖_e`-closure inside `ExtBoundedMap M o Y 0`. -/
theorem range_lipZeroToExtBounded_ssubset_closure_of_not_bdd {M : Type u} [MetricSpace M] {o : M}
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (h : ¬ ∃ C : ℝ, ∀ f : LipZeroMap M o Y, ‖f‖ ≤ C * ‖lipZeroToExtBounded f‖) :
    Set.range (lipZeroToExtBounded (M := M) (o := o) (Y := Y)) ⊂
      closure (Set.range (lipZeroToExtBounded (M := M) (o := o) (Y := Y))) := by
  refine ssubset_iff_subset_ne.mpr ⟨subset_closure, fun heq ↦ h ?_⟩
  let T : LipZeroMap M o Y →L[ℝ] ExtBoundedMap M o Y (0 : Y) := lipZeroToExtBounded
  let F : Submodule ℝ (ExtBoundedMap M o Y (0 : Y)) :=
    (LinearMap.range T.toLinearMap).topologicalClosure
  have hF_closed : IsClosed (F : Set (ExtBoundedMap M o Y (0 : Y))) :=
    Submodule.isClosed_topologicalClosure _
  have hF_complete : CompleteSpace F := hF_closed.completeSpace_coe
  let A : LipZeroMap M o Y →L[ℝ] F :=
    T.codRestrict F (fun f ↦ Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ f))
  have hsurj : Function.Surjective A := by
    rintro ⟨g, hg⟩
    have hg_cl : g ∈ closure (Set.range T) := hg
    rw [← heq] at hg_cl; rcases hg_cl with ⟨f, rfl⟩; exact ⟨f, rfl⟩
  obtain ⟨C, _, hC⟩ := A.exists_preimage_norm_le hsurj
  refine ⟨C, fun f ↦ ?_⟩
  obtain ⟨g, hgf, hnorm⟩ := hC (A f)
  have h_eq : g = f := lipZeroToExtBounded_injective (congrArg Subtype.val hgf)
  subst h_eq; exact hnorm

/-- Properness of the `‖·‖_e`-closure of $\mathrm{Lip}_0([0, 1], \mathbb{R})$ over its
$\mathrm{Lip}(\cdot)$-closed image. -/
theorem range_lipZeroToExtBounded_ssubset_closure_Icc01 :
    Set.range (lipZeroToExtBounded (M := Set.Icc (0 : ℝ) 1) (o := oIcc01) (Y := ℝ)) ⊂
      closure
        (Set.range (lipZeroToExtBounded (M := Set.Icc (0 : ℝ) 1) (o := oIcc01) (Y := ℝ))) :=
  range_lipZeroToExtBounded_ssubset_closure_of_not_bdd
    not_exists_norm_le_mul_norm_lipZeroToExtBounded

end NonEquivalenceAndClosure

section HarmonicSequenceSpace

/-- The compact metric space $M = \{1/n : n \ge 1\} \cup \{0\} \subseteq \mathbb{R}$. -/
def harmonicZeroSet : Set ℝ := { x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ) } ∪ {0}

/-- Distinguished basepoint `0` of `harmonicZeroSet`. -/
def oHarmonic : harmonicZeroSet := ⟨0, Or.inr rfl⟩
@[simp] lemma coe_oHarmonic : (oHarmonic : ℝ) = 0 := rfl

/-- The `(n + 1)`-st reciprocal point `1 / (n + 1)` inside `harmonicZeroSet`. -/
noncomputable def harmonicPt (n : ℕ) : harmonicZeroSet :=
  ⟨1 / ((n + 1 : ℕ) : ℝ), Or.inl ⟨n + 1, by omega, rfl⟩⟩
@[simp] lemma coe_harmonicPt (n : ℕ) : (harmonicPt n : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) := rfl

private lemma harmonicPt_ne_oHarmonic (n : ℕ) : harmonicPt n ≠ oHarmonic := by
  intro h
  have hval : (harmonicPt n : ℝ) = (oHarmonic : ℝ) := congrArg Subtype.val h
  simp only [coe_harmonicPt, coe_oHarmonic] at hval
  have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
  linarith

private lemma harmonicPt_injective : Function.Injective harmonicPt := by
  intro n m h
  have hval : (harmonicPt n : ℝ) = (harmonicPt m : ℝ) := congrArg Subtype.val h
  simp only [coe_harmonicPt, one_div, inv_inj] at hval
  have hnat : n + 1 = m + 1 := Nat.cast_inj.mp hval
  omega

/-- Every point of `harmonicZeroSet` is either `oHarmonic` or `harmonicPt n` for some `n : ℕ`. -/
theorem eq_oHarmonic_or_exists_harmonicPt (z : harmonicZeroSet) :
    z = oHarmonic ∨ ∃ n : ℕ, z = harmonicPt n := by
  rcases z.2 with ⟨m, hm1, hzm⟩ | hz0
  · exact Or.inr ⟨m - 1, Subtype.ext (by simp only [coe_harmonicPt, hzm, Nat.sub_add_cancel hm1])⟩
  · exact Or.inl (Subtype.ext hz0)

private lemma dist_harmonicPt_oHarmonic (n : ℕ) :
    dist (harmonicPt n) oHarmonic = 1 / ((n + 1 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
  simp only [Subtype.dist_eq, coe_harmonicPt, coe_oHarmonic, Real.dist_eq, sub_zero,
    abs_of_pos hpos]

/-- Evaluation sequence $x_n = f(1/(n + 1))$ associated with
`f : ExtBoundedMap harmonicZeroSet oHarmonic ℝ 0`. -/
noncomputable def seqOfHarmonic
    (f : ExtBoundedMap harmonicZeroSet oHarmonic ℝ (0 : ℝ)) (n : ℕ) : ℝ :=
  f ⟨1 / ((n + 1 : ℕ) : ℝ), Or.inl ⟨n + 1, by omega, rfl⟩⟩
@[simp] lemma seqOfHarmonic_apply (f : ExtBoundedMap harmonicZeroSet oHarmonic ℝ (0 : ℝ))
    (n : ℕ) : seqOfHarmonic f n = f (harmonicPt n) := rfl

/-- Every `f : ExtBoundedMap harmonicZeroSet oHarmonic ℝ 0` satisfies
`|seqOfHarmonic f n| ≤ ‖f‖ * (1 / (n + 1))` for all `n : ℕ`. -/
theorem abs_seqOfHarmonic_le (f : ExtBoundedMap harmonicZeroSet oHarmonic ℝ (0 : ℝ)) (n : ℕ) :
    |seqOfHarmonic f n| ≤ ‖f‖ * (1 / ((n + 1 : ℕ) : ℝ)) := by
  simpa only [seqOfHarmonic_apply, Real.norm_eq_abs, dist_harmonicPt_oHarmonic] using
    f.norm_apply_le (harmonicPt n)

/-- Every `f : ExtBoundedMap harmonicZeroSet oHarmonic ℝ 0` induces a sequence in $c_0$:
`seqOfHarmonic f` converges to `0` as `n → ∞`. -/
theorem tendsto_seqOfHarmonic (f : ExtBoundedMap harmonicZeroSet oHarmonic ℝ (0 : ℝ)) :
    Filter.Tendsto (seqOfHarmonic f) Filter.atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun n : ℕ ↦ ‖f‖ * (1 / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ‖f‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ by simpa only [Real.norm_eq_abs] using abs_seqOfHarmonic_le f n) hlim

/-- Function on `harmonicZeroSet` reconstructed from a sequence `x : ℕ → ℝ`, taking `0` at `0` and
`x n` at `1 / (n + 1)`. -/
noncomputable def funOfHarmonicSeq (x : ℕ → ℝ) (z : harmonicZeroSet) : ℝ := by
  classical
  exact if h : ∃ n : ℕ, z = harmonicPt n then x h.choose else 0

@[simp] lemma funOfHarmonicSeq_oHarmonic (x : ℕ → ℝ) : funOfHarmonicSeq x oHarmonic = 0 := by
  classical
  have hnot : ¬ ∃ n : ℕ, oHarmonic = harmonicPt n :=
    fun ⟨n, hn⟩ ↦ harmonicPt_ne_oHarmonic n hn.symm
  simp [funOfHarmonicSeq, hnot]
@[simp] lemma funOfHarmonicSeq_harmonicPt (x : ℕ → ℝ) (n : ℕ) :
    funOfHarmonicSeq x (harmonicPt n) = x n := by
  classical
  have hex : ∃ m : ℕ, harmonicPt n = harmonicPt m := ⟨n, rfl⟩
  simp only [funOfHarmonicSeq, hex, ↓reduceDIte]
  exact congrArg x (harmonicPt_injective hex.choose_spec.symm)

/-- Whenever `|x n| ≤ k * (1 / (n + 1))` for some `k > 0`, `funOfHarmonicSeq x` is extensively
bounded on `(harmonicZeroSet, oHarmonic)` into `(ℝ, 0)`. -/
theorem isExtBounded_funOfHarmonicSeq {x : ℕ → ℝ}
    (hx : ∃ k : ℝ, 0 < k ∧ ∀ n : ℕ, |x n| ≤ k * (1 / ((n + 1 : ℕ) : ℝ))) :
    IsExtBounded oHarmonic (0 : ℝ) (funOfHarmonicSeq x) := by
  obtain ⟨k, hk0, hk⟩ := hx
  refine ⟨k, hk0, fun z ↦ ?_⟩
  rcases eq_oHarmonic_or_exists_harmonicPt z with rfl | ⟨n, rfl⟩
  · simp
  · simpa only [funOfHarmonicSeq_harmonicPt, Real.dist_eq, sub_zero,
      dist_harmonicPt_oHarmonic] using hk n

/-- The linear subspace of sequences $(x_n) \in c_0$ satisfying $|x_n| \le k / (n + 1)$ for some
$k > 0$ and all $n \in \mathbb{N}$. -/
def harmonicSeqSubmodule : Submodule ℝ (ℕ → ℝ) where
  carrier :=
    { x : ℕ → ℝ | Filter.Tendsto x Filter.atTop (𝓝 0) ∧
      ∃ k : ℝ, 0 < k ∧ ∀ n : ℕ, |x n| ≤ k * (1 / ((n + 1 : ℕ) : ℝ)) }
  zero_mem' := ⟨tendsto_const_nhds, 1, zero_lt_one, fun _ ↦ by
    simp only [Pi.zero_apply, abs_zero]; positivity⟩
  add_mem' {x y} hx hy := by
    obtain ⟨hx0, kx, hkx0, hkx⟩ := hx
    obtain ⟨hy0, ky, hky0, hky⟩ := hy
    have hsum0 : Tendsto (x + y) atTop (𝓝 0) := by
      change Tendsto (fun n ↦ x n + y n) atTop (𝓝 0)
      simpa only [add_zero] using hx0.add hy0
    refine ⟨hsum0, kx + ky, add_pos hkx0 hky0, fun n ↦ ?_⟩
    exact (abs_add_le (x n) (y n)).trans
      ((add_le_add (hkx n) (hky n)).trans_eq (add_mul kx ky _).symm)
  smul_mem' c {x} hx := by
    obtain ⟨hx0, kx, hkx0, hkx⟩ := hx
    have hsmul0 : Tendsto (c • x) atTop (𝓝 0) := by
      change Tendsto (fun n ↦ c * x n) atTop (𝓝 0)
      simpa only [mul_zero] using hx0.const_mul c
    refine ⟨hsmul0, |c| * kx + 1, by positivity, fun n ↦ ?_⟩
    change |c * x n| ≤ (|c| * kx + 1) * (1 / ((n + 1 : ℕ) : ℝ))
    calc |c * x n|
      _ = |c| * |x n| := abs_mul c (x n)
      _ ≤ |c| * (kx * (1 / ((n + 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left (hkx n) (abs_nonneg c)
      _ = (|c| * kx) * (1 / ((n + 1 : ℕ) : ℝ)) := (mul_assoc _ _ _).symm
      _ ≤ (|c| * kx + 1) * (1 / ((n + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

@[simp, grind =] lemma mem_harmonicSeqSubmodule_iff {x : ℕ → ℝ} :
    x ∈ harmonicSeqSubmodule ↔ Filter.Tendsto x Filter.atTop (𝓝 0) ∧
      ∃ k : ℝ, 0 < k ∧ ∀ n : ℕ, |x n| ≤ k * (1 / ((n + 1 : ℕ) : ℝ)) := Iff.rfl

/-- Every `f : ExtBoundedMap harmonicZeroSet oHarmonic ℝ 0` maps via `seqOfHarmonic` into
`harmonicSeqSubmodule`. -/
theorem seqOfHarmonic_mem (f : ExtBoundedMap harmonicZeroSet oHarmonic ℝ (0 : ℝ)) :
    seqOfHarmonic f ∈ harmonicSeqSubmodule :=
  ⟨tendsto_seqOfHarmonic f, ‖f‖ + 1, add_pos_of_nonneg_of_pos (norm_nonneg f) zero_lt_one,
    fun n ↦ (abs_seqOfHarmonic_le f n).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

/-- Linear isomorphism identifying `ExtBoundedMap harmonicZeroSet oHarmonic ℝ 0` with
`harmonicSeqSubmodule`. -/
noncomputable def harmonicSeqLinearEquiv :
    ExtBoundedMap harmonicZeroSet oHarmonic ℝ (0 : ℝ) ≃ₗ[ℝ] harmonicSeqSubmodule where
  toFun f := ⟨seqOfHarmonic f, seqOfHarmonic_mem f⟩
  map_add' _ _ := by ext n; rfl
  map_smul' _ _ := by ext n; rfl
  invFun x := ⟨funOfHarmonicSeq x.1, isExtBounded_funOfHarmonicSeq x.2.2⟩
  left_inv f := by ext z; rcases eq_oHarmonic_or_exists_harmonicPt z with rfl | ⟨n, rfl⟩ <;> simp
  right_inv x := by ext n; exact funOfHarmonicSeq_harmonicPt x.1 n

@[simp] lemma coe_harmonicSeqLinearEquiv (f : ExtBoundedMap harmonicZeroSet oHarmonic ℝ (0 : ℝ)) :
    (harmonicSeqLinearEquiv f : ℕ → ℝ) = seqOfHarmonic f := rfl

/-- Exact sequence characterization of $E(\{1/n : n \ge 1\} \cup \{0\}, \mathbb{R})$: a real
sequence `x : ℕ → ℝ` arises as `seqOfHarmonic f` for a (unique) extensively bounded map `f` iff
`x` tends to `0` and satisfies `|x n| ≤ k * (1 / (n + 1))` for some `k > 0`. -/
theorem existsUnique_seqOfHarmonic_iff (x : ℕ → ℝ) :
    (∃! f : ExtBoundedMap harmonicZeroSet oHarmonic ℝ (0 : ℝ), seqOfHarmonic f = x) ↔
      (Filter.Tendsto x Filter.atTop (𝓝 0) ∧
        ∃ k : ℝ, 0 < k ∧ ∀ n : ℕ, |x n| ≤ k * (1 / ((n + 1 : ℕ) : ℝ))) := by
  refine ⟨fun ⟨f, hf, _⟩ ↦ hf ▸ mem_harmonicSeqSubmodule_iff.mp (harmonicSeqLinearEquiv f).2,
    fun hx ↦ ?_⟩
  let xs : harmonicSeqSubmodule := ⟨x, hx⟩
  refine ⟨harmonicSeqLinearEquiv.symm xs,
    congrArg Subtype.val (harmonicSeqLinearEquiv.apply_symm_apply xs), fun g hg ↦ ?_⟩
  apply harmonicSeqLinearEquiv.injective
  rw [harmonicSeqLinearEquiv.apply_symm_apply]
  exact Subtype.ext hg

/-- Set-theoretic range identification of `seqOfHarmonic`. -/
theorem range_seqOfHarmonic :
    Set.range seqOfHarmonic =
      { x : ℕ → ℝ | Filter.Tendsto x Filter.atTop (𝓝 0) ∧
        ∃ k : ℝ, 0 < k ∧ ∀ n : ℕ, |x n| ≤ k * (1 / ((n + 1 : ℕ) : ℝ)) } := by
  ext x
  exact ⟨fun ⟨f, hf⟩ ↦ hf ▸ mem_harmonicSeqSubmodule_iff.mp (harmonicSeqLinearEquiv f).2,
    fun hx ↦ let ⟨f, hf, _⟩ := (existsUnique_seqOfHarmonic_iff x).mpr hx; ⟨f, hf⟩⟩

end HarmonicSequenceSpace
end Papers.arxiv_2410_10677
