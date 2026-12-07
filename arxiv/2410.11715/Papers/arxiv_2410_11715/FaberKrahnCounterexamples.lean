module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rose, "Gaussian upper heat kernel
   bounds and Faber-Krahn inequalities on graphs", arXiv:2410.11715,
   https://arxiv.org/abs/2410.11715v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11715.FaberKrahnConverse

/-!
# Genuine-Carrier Counterexamples Witnessing Converse Faber-Krahn Repairs

This module formalizes genuine-carrier counterexamples witnessing the compiled-source repairs in
Section 7 of Christian Rose's characterization of Gaussian upper heat kernel bounds and relative
Faber-Krahn inequalities on weighted graphs (`arXiv:2410.11715v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_11715.exists_counterexample_unrepaired_choiceScaleA_int`: unified
  counterexample on $\mathbb{Z}$ with $m = \deg_b$ refuting the un-repaired $\alpha$- and
  $\gamma$-independent scale $A_0 = \exp(2^{19 n} e)$ for any $\Phi = \Psi = 1$.
- `Papers.arxiv_2410_11715.exists_counterexample_unrepaired_diam_fin65`: finite-diameter
  counterexample on `Fin 65` showing $2 r \le \mathrm{diam}(X)$ without $2 A r \le \mathrm{diam}(X)$
  fails for every $A > 1$.
- `Papers.arxiv_2410_11715.exists_counterexample_unrepaired_Q_formula_int`: global
  counterexample on $\mathbb{Z}$ with $m = \deg_b$ refuting the $Q(r)$-restricted formulas for
  $A(r)$ and $a(r)$ (`main.tex:2670–2671, 2764–2779`) when $C(x, s)$ grows linearly outside
  $Q(r)$.
- `Papers.arxiv_2410_11715.exists_no_fixedPoint_scaleA_linear_C`: shows the circular
  self-referential equation for $A(r)$ in `main.tex:533` has zero solutions when $C(x, s) = s$.

## Source correspondence & errata (`arXiv:2410.11715v2`, `main.tex:533, 2411–2783`)

- Refutes the omitted $\gamma, \alpha$ dependence in `main.tex:2413, 2531, 2569` on $\mathbb{Z}$,
  the missing diameter hypothesis $2 A r \le \mathrm{diam}(X)$ in `main.tex:2411, 2516` on
  `Fin 65`, the $Q(r)$-restricted $A(r)$/$a(r)$ formulas in `main.tex:2670–2671, 2764–2779`, and
  the implicit fixed-point equation in `main.tex:533`.
-/

public section
open scoped ENNReal
namespace Papers.arxiv_2410_11715
open WeightedGraph

/-! ### Genuine-Carrier Counterexamples Witnessing Source Repairs -/

section SourceErrataCounterexamples

/-- Edge weight on $\mathbb{Z}$ assigning weight $M$ to the two edges $\{-1, 0\}$ and $\{0, 1\}$
incident to the origin and weight $1$ to all other nearest-neighbor edges $|j - k| = 1$. -/
private noncomputable def bumpIntWeight (M : ℝ) (j k : ℤ) : ℝ :=
  if |j - k| = 1 then (if j = 0 ∨ k = 0 then M else 1) else 0

private lemma bumpIntWeight_eq_zero_of_notMem (M : ℝ) (j k : ℤ)
    (hk : k ∉ ({j - 1, j + 1} : Finset ℤ)) : bumpIntWeight M j k = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [bumpIntWeight, show |j - k| ≠ 1 from fun h ↦ by
    rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at h; omega]

private lemma isGraphWeight_bumpIntWeight {M : ℝ} (hM : 1 ≤ M) :
    IsGraphWeight (bumpIntWeight M) := by
  refine ⟨fun j k ↦ ?_, fun j k ↦ ?_, fun j ↦ by simp [bumpIntWeight],
    fun j ↦ summable_of_ne_finset_zero (bumpIntWeight_eq_zero_of_notMem M j)⟩
  · dsimp only [bumpIntWeight]; split_ifs <;> linarith
  · simp only [bumpIntWeight, abs_sub_comm]; congr 2; exact propext or_comm

private lemma isLocallyFiniteWeight_bumpIntWeight (M : ℝ) :
    IsLocallyFiniteWeight (bumpIntWeight M) := fun j ↦
  ({j - 1, j + 1} : Finset ℤ).finite_toSet.subset fun k hk ↦ Finset.mem_coe.mpr
    (by by_contra h; exact hk (bumpIntWeight_eq_zero_of_notMem M j k h))

private lemma supportGraph_bumpIntWeight_eq {M : ℝ} (hM : 1 ≤ M) :
    supportGraph (bumpIntWeight M) (isGraphWeight_bumpIntWeight hM) =
      supportGraph intGraphWeight isGraphWeight_intGraphWeight := by
  ext j k; simp only [supportGraph_adj, bumpIntWeight, intGraphWeight_def]
  by_cases h1 : |j - k| = 1 <;> simp [h1]; split_ifs <;> linarith

private lemma weightedDegree_bumpIntWeight_eq (M : ℝ) (j : ℤ) :
    weightedDegree (bumpIntWeight M) j =
      bumpIntWeight M j (j - 1) + bumpIntWeight M j (j + 1) := by
  rw [weightedDegree_def, tsum_eq_sum (bumpIntWeight_eq_zero_of_notMem M j)]
  exact Finset.sum_pair (by omega : j - 1 ≠ j + 1)

private lemma weightedDegree_bumpIntWeight_bounds {M : ℝ} (hM : 1 ≤ M) (j : ℤ) :
    2 ≤ weightedDegree (bumpIntWeight M) j ∧ weightedDegree (bumpIntWeight M) j ≤ 2 * M := by
  rw [weightedDegree_bumpIntWeight_eq M j]
  have h1 : |j - (j - 1)| = 1 := by rw [show j - (j - 1) = 1 by ring]; norm_num
  have h2 : |j - (j + 1)| = 1 := by rw [show j - (j + 1) = -1 by ring]; norm_num
  simp only [bumpIntWeight, h1, h2, ↓reduceIte]; split_ifs <;> constructor <;> linarith

private lemma subsetMeasure_intDist_ball_le {M : ℝ} (hM : 1 ≤ M) (x : ℤ) {s : ℝ} (hs : 0 ≤ s) :
    subsetMeasure (weightedDegree (bumpIntWeight M)) (intrinsicBall intDist x s) ≤
      (4 * s + 6) * M := by
  let m := weightedDegree (bumpIntWeight M); let N : ℕ := Nat.floor s + 1
  let F : Finset ℤ := Finset.Icc (x - (N : ℤ)) (x + (N : ℤ))
  have hsub : intrinsicBall intDist x s ⊆ (F : Set ℤ) := fun y hy ↦ by
    rw [mem_intrinsicBall, intDist_def] at hy
    have hlt : |(x : ℝ) - (y : ℝ)| < (N : ℝ) :=
      hy.trans_lt (by simpa [N] using Nat.lt_floor_add_one s)
    have hlt_int : |x - y| < (N : ℤ) := by exact_mod_cast hlt
    rw [abs_lt] at hlt_int; exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hm_nn : ∀ z, 0 ≤ m z := fun z ↦ by linarith [(weightedDegree_bumpIntWeight_bounds hM z).1]
  have hmeas_F : subsetMeasure m (F : Set ℤ) ≤ (2 * (N : ℝ) + 1) * (2 * M) := by
    rw [subsetMeasure_coe_finset]
    refine (Finset.sum_le_sum fun z _ ↦ (weightedDegree_bumpIntWeight_bounds hM z).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [F]; rw [Int.card_Icc]
    rw [show (x + (N : ℤ) + 1 - (x - (N : ℤ))).toNat = 2 * N + 1 by omega]
    push_cast; ring_nf; rfl
  have hN_le : (N : ℝ) ≤ s + 1 := by dsimp only [N]; push_cast; linarith [Nat.floor_le hs]
  exact (subsetMeasure_mono_of_finite hm_nn F.finite_toSet hsub).trans
    (hmeas_F.trans (by nlinarith))

/-- Unified genuine-carrier counterexample on $\mathbb{Z}$ with normalizing measure $m = \deg_b$,
combinatorial walk distance $\rho = \mathrm{intDist}$, and $\mathrm{diam}(\mathbb{Z}) = \top$,
refuting the un-repaired $\alpha$/$\gamma$-independent scale
$A_0 = \exp(2^{19 n} e \Phi^{10} \Psi)$ at $R_1 = 4$, $R_2 = 32$, $n = 50$, $\Phi = \Psi = 1$. -/
theorem exists_counterexample_unrepaired_choiceScaleA_int :
    ∃ (b : ℤ → ℤ → ℝ) (hb : IsGraphWeight b),
      IsLocallyFiniteWeight b ∧ (supportGraph b hb).Connected ∧
      intrinsicDiam (combinatorialDist b hb) = ⊤ ∧
      ∃ (α γ : ℝ),
        let m := weightedDegree b; let ρ := combinatorialDist b hb
        let n : ℝ := 50; let R₁ : ℝ := 4; let R₂ : ℝ := 32
        let A₀ := Real.exp ((2 : ℝ) ^ (19 * n) * Real.exp 1)
        let a := (1 / (γ * α ^ 11 * Real.log A₀)) ^ (2 / n) * (1 / A₀ ^ 2)
        1 ≤ α ∧ normalizingGamma n α R₁ ≤ γ ∧
        subsetMeasure m (intrinsicBall ρ 0 R₂) *
          setSup (fun x ↦ 1 / m x) (intrinsicBall ρ 0 R₂) ≤ γ * (R₂ / R₁) ^ n ∧
        subsetMeasure m (intrinsicBall ρ 0 (A₀ * R₂)) *
          setSup (fun x ↦ 1 / m x) (intrinsicBall ρ 0 (A₀ * R₂)) ≤ γ * (A₀ * R₂ / R₁) ^ n ∧
        OnDiagonalBound b m ρ R₁ (2 * A₀ * R₂) (fun _ _ ↦ α) (intrinsicBall ρ 0 (A₀ * R₂)) ∧
        VolumeDoublingUpTo m ρ (2 * A₀ * R₂) (fun _ _ _ ↦ α) (fun _ _ ↦ n)
          (intrinsicBall ρ 0 (A₀ * R₂)) ∧
        ¬ FaberKrahn b m ρ R₂ R₂ (fun _ _ ↦ a) (fun _ _ ↦ n) {0} := by
  let n : ℝ := 50; let R₁ : ℝ := 4; let R₂ : ℝ := 32
  let A₀ : ℝ := Real.exp ((2 : ℝ) ^ (19 * n) * Real.exp 1)
  have hA₀_gt_1 : 1 < A₀ := Real.one_lt_exp_iff.mpr (by positivity)
  have hlogA₀_pos : 0 < Real.log A₀ := Real.log_pos hA₀_gt_1
  let R_max : ℝ := 2 * A₀ * R₂; let K₀ : ℝ := 2 * R_max + 3
  have hK₀_ge : 1 ≤ K₀ := by dsimp only [K₀, R_max, R₂]; linarith
  let C_γ : ℝ := (2 : ℝ) ^ (19 * n) * K₀ ^ 10 * A₀ ^ n * max 1 (R₁ ^ n)
  have hC_γ_ge : 1 ≤ C_γ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (by norm_num))
        (one_le_pow₀ hK₀_ge)) (Real.one_le_rpow hA₀_gt_1.le (by norm_num))) (le_max_left 1 _)
  let C_a : ℝ := (1 / (C_γ * K₀ ^ 11 * Real.log A₀)) ^ (2 / n) * (1 / A₀ ^ 2) / R₂ ^ 2
  have hC_a_pos : 0 < C_a := by dsimp only [C_a]; positivity
  let M : ℝ := max 1 ((2 / C_a) ^ (25 / 4 : ℝ))
  have hM : 1 ≤ M := le_max_left 1 _; have hM_pos : 0 < M := zero_lt_one.trans_le hM
  let hb := isGraphWeight_bumpIntWeight hM; have hfin := isLocallyFiniteWeight_bumpIntWeight M
  have hG_eq := supportGraph_bumpIntWeight_eq hM
  have hconn : (supportGraph (bumpIntWeight M) hb).Connected :=
    hG_eq ▸ connected_supportGraph_intGraphWeight
  have hρ_eq : combinatorialDist (bumpIntWeight M) hb = intDist := by
    rw [combinatorialDist_def, ← combinatorialDist_intGraphWeight, combinatorialDist_def, hG_eq]
  have hdiam_top : intrinsicDiam (combinatorialDist (bumpIntWeight M) hb) = ⊤ := by
    rw [hρ_eq, intrinsicDiam_int_eq_top]
  let m := weightedDegree (bumpIntWeight M)
  have hG : IsIntrinsicPathMetric (bumpIntWeight M) m intDist :=
    hρ_eq ▸ isIntrinsicPathMetric_normalizing hb hfin hconn
  let α : ℝ := K₀ * M; let γ : ℝ := C_γ * M ^ 10
  refine ⟨bumpIntWeight M, hb, hfin, hconn, hdiam_top, α, γ, ?_⟩; dsimp only
  have hα_ge : 1 ≤ α := one_le_mul_of_one_le_of_one_le hK₀_ge hM
  have hγ_ge_norm : normalizingGamma n α R₁ ≤ γ := by
    rw [normalizingGamma_def]; dsimp only [γ, C_γ, α]; rw [mul_pow,
      show (2 : ℝ) ^ (19 * n) * (K₀ ^ 10 * M ^ 10) * max 1 (R₁ ^ n) =
        ((2 : ℝ) ^ (19 * n) * K₀ ^ 10 * max 1 (R₁ ^ n)) * M ^ 10 by ring]
    exact mul_le_mul_of_nonneg_right
      (by have := Real.one_le_rpow hA₀_gt_1.le (by norm_num : (0 : ℝ) ≤ n); nlinarith)
      (by positivity)
  have hm_pos : ∀ z : ℤ, 0 < m z := fun z ↦
    two_pos.trans_le (weightedDegree_bumpIntWeight_bounds hM z).1
  have hmeas_sup : ∀ R : ℝ, R₂ ≤ R → R ≤ R_max →
      subsetMeasure m (intrinsicBall intDist 0 R) *
        setSup (fun x ↦ 1 / m x) (intrinsicBall intDist 0 R) ≤ γ * (R / R₁) ^ n := by
    intro R hR_ge hR_le; have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) hR_ge
    obtain ⟨z, _, hsup⟩ := exists_mem_eq_setSup_of_finite (fun x ↦ 1 / m x) (hG.hballs 0 R)
      ⟨0, self_mem_intrinsicBall hG.isPseudometric 0 hR_pos.le⟩
    have hsup_le : setSup (fun x ↦ 1 / m x) (intrinsicBall intDist 0 R) ≤ 1 / 2 := by
      rw [hsup, abs_of_pos (one_div_pos.mpr (hm_pos z))]
      exact one_div_le_one_div_of_le two_pos (weightedDegree_bumpIntWeight_bounds hM z).1
    have hball_le : subsetMeasure m (intrinsicBall intDist 0 R) ≤ 2 * α :=
      (subsetMeasure_intDist_ball_le hM 0 hR_pos.le).trans (by dsimp only [α, K₀]; nlinarith)
    have hprod_le : subsetMeasure m (intrinsicBall intDist 0 R) *
        setSup (fun x ↦ 1 / m x) (intrinsicBall intDist 0 R) ≤ α := by
      linarith [mul_le_mul hball_le hsup_le (setSup_nonneg _ _) (by positivity)]
    have hK_le : K₀ ≤ C_γ := by
      have hK10 : K₀ ≤ K₀ ^ 10 := le_self_pow₀ hK₀_ge (by omega)
      have hrest : 1 ≤ (2 : ℝ) ^ (19 * n) * A₀ ^ n * max 1 (R₁ ^ n) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (by norm_num))
            (Real.one_le_rpow hA₀_gt_1.le (by norm_num))) (le_max_left 1 _)
      dsimp only [C_γ]; nlinarith
    have hα_le_γ : α ≤ γ :=
      mul_le_mul hK_le (le_self_pow₀ hM (by omega)) hM_pos.le (by positivity)
    exact hprod_le.trans (hα_le_γ.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow ((one_le_div (by norm_num)).mpr (by dsimp only [R₁, R₂] at *; linarith))
        (by norm_num))))
  have hOD : OnDiagonalBound (bumpIntWeight M) m intDist R₁ R_max (fun _ _ ↦ α)
      (intrinsicBall intDist 0 (A₀ * R₂)) := fun x _ t ht htIcc ↦ by
    have hp_diag : minimalHeatKernel (bumpIntWeight M) m t x x ≤ 1 / 2 :=
      (minimalHeatKernel_diag_le_inv hb hm_pos ht.le x).trans
        (one_div (m x) ▸ one_div_le_one_div_of_le two_pos
          (weightedDegree_bumpIntWeight_bounds hM x).1)
    have hst_le : Real.sqrt t ≤ R_max :=
      (Real.sqrt_le_sqrt htIcc.2).trans_eq (Real.sqrt_sq (by positivity))
    have hmB_le : subsetMeasure m (intrinsicBall intDist x (Real.sqrt t)) ≤ 2 * α :=
      (subsetMeasure_intDist_ball_le hM x (Real.sqrt_nonneg t)).trans
        (by dsimp only [α, K₀]; nlinarith)
    exact hp_diag.trans ((le_div_iff₀ (subsetMeasure_intrinsicBall_pos hG x
      (Real.sqrt_nonneg t))).mpr (by linarith))
  have hVD : VolumeDoublingUpTo m intDist R_max (fun _ _ _ ↦ α) (fun _ _ ↦ n)
      (intrinsicBall intDist 0 (A₀ * R₂)) := fun x _ s R hs hR hRmax ↦ by
    have hmBs_ge : 2 ≤ subsetMeasure m (intrinsicBall intDist x s) :=
      (weightedDegree_bumpIntWeight_bounds hM x).1.trans
        ((subsetMeasure_singleton m x).symm.trans_le
          (subsetMeasure_mono_of_finite hG.hm.nonneg (hG.hballs x s)
            (Set.singleton_subset_iff.mpr (self_mem_intrinsicBall hG.isPseudometric x hs.le))))
    have hmBR_le : subsetMeasure m (intrinsicBall intDist x R) ≤ 2 * α :=
      (subsetMeasure_intDist_ball_le hM x (hs.le.trans hR)).trans
        (by dsimp only [α, K₀]; nlinarith)
    exact ((div_le_iff₀ (two_pos.trans_le hmBs_ge)).mpr (by nlinarith)).trans
      (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow ((one_le_div hs).mpr hR) (by norm_num)))
  have hnot_fk : ¬ FaberKrahn (bumpIntWeight M) m intDist R₂ R₂
      (fun _ _ ↦ (1 / (γ * α ^ 11 * Real.log A₀)) ^ (2 / n) * (1 / A₀ ^ 2))
      (fun _ _ ↦ n) {0} := fun hfk ↦ by
    let S_set : Finset ℤ := {-1, 0, 1}; let U : Set ℤ := (S_set : Set ℤ)
    have hU_ne : U.Nonempty := ⟨0, by simp [U, S_set]⟩
    have hU_sub : U ⊆ intrinsicBall intDist 0 R₂ := fun z hz ↦ by
      simp only [U, S_set, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;> norm_num [mem_intrinsicBall, intDist_def, R₂]
    let φ : ℤ →₀ ℝ := Finsupp.single (-1) 1 + Finsupp.single 0 1 + Finsupp.single 1 1
    have hφ_ne : φ ≠ 0 := fun h ↦ by have h0 := DFunLike.congr_fun h 0; simp [φ] at h0
    have hφ_supp : φ.support ⊆ S_set := fun z hz ↦ by
      by_contra hnot; simp only [S_set, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact Finsupp.mem_support_iff.mp hz (by simp [φ, hnot.1, hnot.2.1, hnot.2.2])
    have hnorm_ge : 2 * M ≤ weightedNormSq m φ := by
      rw [weightedNormSq_eq_sum_of_support_subset hφ_supp]
      have hsum : ∑ x ∈ S_set, m x * (φ x) ^ 2 = m (-1) + m 0 + m 1 := by
        simp only [S_set]; rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]; simp [φ]; ring
      have hm0 : m 0 = 2 * M := by
        dsimp only [m]; rw [weightedDegree_bumpIntWeight_eq M 0]; simp [bumpIntWeight]; ring
      linarith [hm_pos (-1), hm_pos 1]
    have hlap_pair (x : ℤ) : formalLaplacian (bumpIntWeight M) φ x =
        bumpIntWeight M x (x - 1) * (φ x - φ (x - 1)) +
          bumpIntWeight M x (x + 1) * (φ x - φ (x + 1)) := by
      rw [formalLaplacian_def, tsum_eq_sum fun y hy ↦ by
        rw [bumpIntWeight_eq_zero_of_notMem M x y hy, zero_mul]]
      exact Finset.sum_pair (by omega : x - 1 ≠ x + 1)
    have hform_eq : schrodingerForm (bumpIntWeight M) 0 φ = 2 := by
      rw [schrodingerForm_def, ← green_formula_finsupp hb φ φ, Finset.sum_subset hφ_supp
        (fun x _ hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, zero_mul])]
      simp only [S_set, formalSchrodinger_zero_pot]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        hlap_pair (-1), hlap_pair 0, hlap_pair 1]; simp [bumpIntWeight, φ]; norm_num
    have heig_le : dirichletEigenvalue (bumpIntWeight M) m U ≤ 1 / M := by
      have hdiv := dirichletEigenvalue_le_div hb hm_pos hφ_ne (Finset.coe_subset.mpr hφ_supp)
      rw [hform_eq] at hdiv
      exact hdiv.trans ((div_le_div_of_nonneg_left two_pos.le (by positivity) hnorm_ge).trans_eq
        (by field_simp [hM_pos.ne']))
    have hfk_U := hfk 0 (Set.mem_singleton 0) R₂ ⟨le_rfl, le_rfl⟩ U hU_ne hU_sub
    have hmU_pos := subsetMeasure_pos_of_nonempty_finite hG.hm hU_ne S_set.finite_toSet
    have hrat_ge_1 : 1 ≤
        (subsetMeasure m (intrinsicBall intDist 0 R₂) / subsetMeasure m U) ^ (2 / n) :=
      Real.one_le_rpow ((one_le_div hmU_pos).mpr
        (subsetMeasure_mono_of_finite hG.hm.nonneg (hG.hballs 0 R₂) hU_sub)) (by norm_num)
    have ha_div_eq : ((1 / (γ * α ^ 11 * Real.log A₀)) ^ (2 / n) * (1 / A₀ ^ 2)) / R₂ ^ 2 =
        (C_a * M ^ (4 / 25 : ℝ)) / M := by
      dsimp only [C_a, γ, α, n]
      have hM21 : M ^ (-21 : ℝ) = 1 / M ^ 21 := by
        rw [show (-21 : ℝ) = -((21 : ℕ) : ℝ) by norm_num, Real.rpow_neg hM_pos.le,
          Real.rpow_natCast, ← one_div]
      have hsplit : 1 / (C_γ * M ^ 10 * (K₀ * M) ^ 11 * Real.log A₀) =
          (1 / (C_γ * K₀ ^ 11 * Real.log A₀)) * (M ^ (-21 : ℝ)) := by
        rw [hM21]; field_simp [hM_pos.ne', hlogA₀_pos.ne',
          (zero_lt_one.trans_le hC_γ_ge).ne', (zero_lt_one.trans_le hK₀_ge).ne']
      rw [hsplit, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM_pos.le,
        show (-21 : ℝ) * (2 / 50) = 4 / 25 - 1 by norm_num, Real.rpow_sub hM_pos,
        Real.rpow_one]; ring
    have h2_le_CaM : 2 ≤ C_a * M ^ (4 / 25 : ℝ) := by
      have hrp := Real.rpow_le_rpow (by positivity)
        (le_max_right 1 _ : (2 / C_a) ^ (25 / 4 : ℝ) ≤ M) (by norm_num : (0 : ℝ) ≤ 4 / 25)
      rw [← Real.rpow_mul (by positivity), show (25 / 4 : ℝ) * (4 / 25) = 1 by norm_num,
        Real.rpow_one] at hrp
      exact (div_le_iff₀' hC_a_pos).mp hrp
    have h2M_le : 2 / M ≤ dirichletEigenvalue (bumpIntWeight M) m U :=
      (div_le_div_of_nonneg_right h2_le_CaM hM_pos.le).trans
        (ha_div_eq ▸ (le_mul_of_one_le_right (by positivity) hrat_ge_1).trans hfk_U)
    linarith [div_lt_div_of_pos_right one_lt_two hM_pos]
  rw [hρ_eq]; exact ⟨hα_ge, hγ_ge_norm, hmeas_sup R₂ le_rfl (by dsimp only [R_max]; nlinarith),
    hmeas_sup (A₀ * R₂) (by nlinarith) (by dsimp only [R_max]; linarith), hOD, hVD, hnot_fk⟩

/-- Nearest-neighbor path weight on `Fin 65`. -/
private def fin65Weight (i j : Fin 65) : ℝ :=
  if |(i.val : ℤ) - (j.val : ℤ)| = 1 then 1 else 0

private lemma isGraphWeight_fin65Weight : IsGraphWeight fin65Weight := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ by simp only [fin65Weight, abs_sub_comm],
    fun i ↦ by simp [fin65Weight], fun _ ↦ (hasSum_fintype _).summable⟩
  dsimp only [fin65Weight]; split_ifs <;> norm_num

private lemma exists_fin65_walk (a d : ℕ) (had : a + d < 65) :
    ∃ p : (supportGraph fin65Weight isGraphWeight_fin65Weight).Walk ⟨a, by omega⟩ ⟨a + d, had⟩,
      p.weight (fun _ _ ↦ (1 : ℝ)) = d := by
  induction d with
  | zero => exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | succ d ih =>
    obtain ⟨p, hp⟩ := ih (by omega)
    have hadj : (supportGraph fin65Weight isGraphWeight_fin65Weight).Adj
        ⟨a + d, by omega⟩ ⟨a + (d + 1), had⟩ := by
      rw [supportGraph_adj]; dsimp only [fin65Weight]
      rw [show |((a + d : ℕ) : ℤ) - ((a + (d + 1) : ℕ) : ℤ)| = 1 by
        rw [show ((a + d : ℕ) : ℤ) - ((a + (d + 1) : ℕ) : ℤ) = -1 by omega]; norm_num]; norm_num
    exact ⟨p.concat hadj, by rw [SimpleGraph.Walk.weight_concat, hp]; push_cast; ring⟩

/-- Genuine finite-diameter counterexample on `Fin 65` ($\mathrm{diam} = 64 = 2 \cdot 32$),
showing $2 r \le \mathrm{diam}(X)$ without $2 A r \le \mathrm{diam}(X)$ fails for all $A > 1$. -/
theorem exists_counterexample_unrepaired_diam_fin65 :
    ∃ (b : Fin 65 → Fin 65 → ℝ) (hb : IsGraphWeight b),
      let m := weightedDegree b; let ρ := combinatorialDist b hb; let o : Fin 65 := ⟨32, by omega⟩
      IsIntrinsicPathMetric b m ρ ∧ jumpSize b ρ = 1 ∧ ENNReal.ofReal (2 * 32) ≤ intrinsicDiam ρ ∧
      ∃ (α γ : ℝ), 1 ≤ α ∧ 1 ≤ γ ∧
        (∀ A : ℝ, 1 < A →
          subsetMeasure m (intrinsicBall ρ o 32) *
            setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o 32) ≤ γ * (32 / 4 : ℝ) ^ (1 : ℝ) ∧
          subsetMeasure m (intrinsicBall ρ o (A * 32)) *
            setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o (A * 32)) ≤
              γ * (A * 32 / 4 : ℝ) ^ (1 : ℝ) ∧
          OnDiagonalBound b m ρ 4 (2 * A * 32) (fun _ _ ↦ α) (intrinsicBall ρ o (A * 32)) ∧
          VolumeDoublingUpTo m ρ (2 * A * 32) (fun _ _ _ ↦ α) (fun _ _ ↦ 1)
            (intrinsicBall ρ o (A * 32))) ∧
        ∀ a n' : ℝ, 0 < a → ¬ FaberKrahn b m ρ 32 32 (fun _ _ ↦ a) (fun _ _ ↦ n') {o} := by
  let hb := isGraphWeight_fin65Weight; let G := supportGraph fin65Weight hb
  have hfin : IsLocallyFiniteWeight fin65Weight := fun _ ↦ Set.toFinite _
  have hconn : G.Connected := ⟨fun i j ↦ by
    rcases le_total i.val j.val with hij | hji
    · obtain ⟨p, _⟩ := exists_fin65_walk i.val (j.val - i.val) (by omega)
      exact (Fin.ext (by dsimp; omega) : (⟨i.val + (j.val - i.val), by omega⟩ : Fin 65) = j) ▸ ⟨p⟩
    · obtain ⟨p, _⟩ := exists_fin65_walk j.val (i.val - j.val) (by omega)
      exact (Fin.ext (by dsimp; omega) :
        (⟨j.val + (i.val - j.val), by omega⟩ : Fin 65) = i) ▸ ⟨p.reverse⟩⟩
  let m := weightedDegree fin65Weight; let ρ := combinatorialDist fin65Weight hb
  have hG := isIntrinsicPathMetric_normalizing hb hfin hconn
  have hS := jumpSize_combinatorialDist_eq_one hb hconn
  have hρ_64 : (64 : ℝ) ≤ ρ ⟨0, by omega⟩ ⟨64, by omega⟩ := by
    have hlow : ∀ {u v : Fin 65} (p : G.Walk u v),
        |(u.val : ℝ) - (v.val : ℝ)| ≤ p.weight (fun _ _ ↦ 1) := by
      intro u v p; induction p with
      | nil => simp
      | @cons a b c hadj q ih =>
        rw [SimpleGraph.Walk.weight_cons]; rw [supportGraph_adj] at hadj
        dsimp only [fin65Weight] at hadj
        have hab : |(a.val : ℤ) - (b.val : ℤ)| = 1 := by
          split_ifs at hadj with h
          · exact h
          · exact absurd hadj (lt_irrefl 0)
        have hab_r : |(a.val : ℝ) - (b.val : ℝ)| = 1 := by exact_mod_cast hab
        linarith [abs_sub_le (a.val : ℝ) (b.val : ℝ) (c.val : ℝ)]
    obtain ⟨p⟩ := hconn ⟨0, by omega⟩ ⟨64, by omega⟩
    dsimp only [ρ]; rw [combinatorialDist_def, SimpleGraph.weightedDist_def]
    exact le_csInf ⟨p.weight (fun _ _ ↦ 1), p, rfl⟩ fun _ ⟨q, hq⟩ ↦ hq ▸ by simpa using hlow q
  have hdiam : ENNReal.ofReal (2 * 32) ≤ intrinsicDiam ρ :=
    (ENNReal.ofReal_le_ofReal (by linarith : 2 * (32 : ℝ) ≤ ρ ⟨0, by omega⟩ ⟨64, by omega⟩)).trans
      (ofReal_le_intrinsicDiam ρ ⟨0, by omega⟩ ⟨64, by omega⟩)
  have hm_ge_1 : ∀ i : Fin 65, 1 ≤ m i := fun i ↦ by
    dsimp only [m]; rw [weightedDegree_def, tsum_fintype]
    obtain ⟨k, hk⟩ : ∃ k : Fin 65, |(i.val : ℤ) - (k.val : ℤ)| = 1 :=
      if hi : i.val < 64 then
        ⟨⟨i.val + 1, by omega⟩, by rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; dsimp; omega⟩
      else
        ⟨⟨63, by omega⟩, by have := i.isLt; rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; dsimp; omega⟩
    exact (by simp [fin65Weight, hk] : (1 : ℝ) ≤ fin65Weight i k).trans
      (Finset.single_le_sum (fun j _ ↦ hb.nonneg i j) (Finset.mem_univ k))
  have hm_univ_le : ∀ S_set : Set (Fin 65), subsetMeasure m S_set ≤ 4225 := fun S_set ↦ by
    refine (subsetMeasure_mono_of_finite hG.hm.nonneg
      Set.finite_univ (Set.subset_univ _)).trans ?_
    rw [← Finset.coe_univ, subsetMeasure_coe_finset]
    have hm_le_65 : ∀ i : Fin 65, m i ≤ 65 := fun i ↦ by
      dsimp only [m]; rw [weightedDegree_def, tsum_fintype]
      exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun j _ ↦ by
        dsimp only [fin65Weight]; split_ifs <;> norm_num).trans (by norm_num)
    exact (Finset.sum_le_sum (g := fun _ ↦ (65 : ℝ)) fun i _ ↦ hm_le_65 i).trans (by norm_num)
  let o : Fin 65 := ⟨32, by omega⟩
  have hBo_univ : intrinsicBall ρ o 32 = Set.univ := by
    ext k; simp only [mem_intrinsicBall, Set.mem_univ, iff_true]
    rcases le_total 32 k.val with hk | hk
    · obtain ⟨p, hp⟩ := exists_fin65_walk 32 (k.val - 32) (by omega)
      have hk_eq : (⟨32 + (k.val - 32), by omega⟩ : Fin 65) = k := Fin.ext (by dsimp; omega)
      dsimp only [ρ]; rw [← hk_eq, combinatorialDist_def]
      exact (G.weightedDist_le_weight (fun _ _ _ ↦ zero_le_one) p).trans
        (hp.trans_le (by exact_mod_cast (by have := k.isLt; omega : k.val - 32 ≤ 32)))
    · obtain ⟨p, hp⟩ := exists_fin65_walk k.val (32 - k.val) (by omega)
      dsimp only [ρ]; rw [← (Fin.ext (by dsimp [o]; omega) :
        (⟨k.val + (32 - k.val), by omega⟩ : Fin 65) = o), combinatorialDist_def,
        G.weightedDist_symm (fun _ _ ↦ rfl)]
      exact (G.weightedDist_le_weight (fun _ _ _ ↦ zero_le_one) p).trans
        (hp.trans_le (by exact_mod_cast (by omega : 32 - k.val ≤ 32)))
  refine ⟨fin65Weight, hb, hG, hS, hdiam, 4225, 4225, by norm_num, by norm_num, ?_, ?_⟩
  · intro A hA
    have hsup1 : ∀ R : ℝ, 0 ≤ R →
        setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o R) ≤ 1 := fun R hR ↦ by
      obtain ⟨z, _, hsup⟩ := exists_mem_eq_setSup_of_finite (fun x ↦ 1 / m x) (hG.hballs o R)
        ⟨o, self_mem_intrinsicBall hG.isPseudometric o hR⟩
      rw [hsup, abs_of_pos (one_div_pos.mpr (hG.hm z))]
      exact div_le_one_of_le₀ (hm_ge_1 z) (hG.hm.nonneg z)
    refine ⟨(mul_le_mul (hm_univ_le _) (hsup1 32 (by norm_num)) (setSup_nonneg _ _)
        (by norm_num)).trans (by norm_num),
      (mul_le_mul (hm_univ_le _) (hsup1 (A * 32) (by positivity)) (setSup_nonneg _ _)
        (by norm_num)).trans (by rw [Real.rpow_one]; nlinarith), ?_, ?_⟩
    · intro x _ t ht _
      have hp_le : minimalHeatKernel fin65Weight m t x x ≤ 1 :=
        (minimalHeatKernel_diag_le_inv hb hG.hm ht.le x).trans
          (one_div (m x) ▸ div_le_one_of_le₀ (hm_ge_1 x) (hG.hm.nonneg x))
      exact hp_le.trans ((one_le_div (subsetMeasure_intrinsicBall_pos hG x
        (Real.sqrt_nonneg t))).mpr (hm_univ_le _))
    · intro x _ s R hs hR _
      have hmBs_ge : 1 ≤ subsetMeasure m (intrinsicBall ρ x s) :=
        (hm_ge_1 x).trans ((subsetMeasure_singleton m x).symm.trans_le
          (subsetMeasure_mono_of_finite hG.hm.nonneg (hG.hballs x s)
            (Set.singleton_subset_iff.mpr (self_mem_intrinsicBall hG.isPseudometric x hs.le))))
      exact ((div_le_iff₀ (zero_lt_one.trans_le hmBs_ge)).mpr
        (by linarith [hm_univ_le (intrinsicBall ρ x R)])).trans (le_mul_of_one_le_right
          (by norm_num) (by rw [Real.rpow_one]; exact (one_le_div hs).mpr hR))
  · intro a n' ha hfk
    let φ : Fin 65 →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)
    have hφ_apply : (φ : Fin 65 → ℝ) = fun _ ↦ 1 := rfl
    have hφ_ne : φ ≠ 0 := fun h ↦ by have := DFunLike.congr_fun h o; simp [φ] at this
    have hform_zero : schrodingerForm fin65Weight 0 φ = 0 := by
      rw [schrodingerForm_def, ← green_formula_finsupp hb φ φ]
      exact Finset.sum_eq_zero fun x _ ↦ by
        rw [formalSchrodinger_zero_pot, hφ_apply, formalLaplacian_const, mul_zero]
    have heig_le_0 : dirichletEigenvalue fin65Weight m Set.univ ≤ 0 := by
      have hdiv := dirichletEigenvalue_le_div hb hG.hm hφ_ne (Set.subset_univ _)
      rwa [hform_zero, zero_div] at hdiv
    have hfk_univ := hfk o (Set.mem_singleton o) 32 ⟨le_rfl, le_rfl⟩ Set.univ ⟨o, trivial⟩
      (by rw [hBo_univ])
    have hm_univ_pos := subsetMeasure_pos_of_nonempty_finite hG.hm ⟨o, trivial⟩ Set.finite_univ
    rw [hBo_univ, div_self hm_univ_pos.ne', Real.one_rpow, mul_one] at hfk_univ
    linarith [div_pos ha (by norm_num : (0 : ℝ) < 32 ^ 2)]

/-- Edge weight on $\mathbb{Z}$ equal to $\varepsilon \in (0, 1]$ on $\{-33, -32\}$ and
$\{32, 33\}$ and $1$ on all other nearest-neighbor edges $|j - k| = 1$. -/
private noncomputable def cutIntWeight (eps : ℝ) (j k : ℤ) : ℝ :=
  if |j - k| = 1 then
    if (j = 32 ∧ k = 33) ∨ (j = 33 ∧ k = 32) ∨ (j = -32 ∧ k = -33) ∨ (j = -33 ∧ k = -32)
    then eps else 1
  else 0

private lemma cutIntWeight_eq_zero_of_notMem (eps : ℝ) (j k : ℤ)
    (hk : k ∉ ({j - 1, j + 1} : Finset ℤ)) : cutIntWeight eps j k = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [cutIntWeight, show |j - k| ≠ 1 from fun h ↦ by
    rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at h; omega]

private lemma isGraphWeight_cutIntWeight {eps : ℝ} (heps : 0 < eps) :
    IsGraphWeight (cutIntWeight eps) := by
  refine ⟨fun j k ↦ ?_, fun j k ↦ ?_, fun j ↦ by simp [cutIntWeight],
    fun j ↦ summable_of_ne_finset_zero (cutIntWeight_eq_zero_of_notMem eps j)⟩
  · dsimp only [cutIntWeight]; split_ifs <;> linarith
  · simp only [cutIntWeight, abs_sub_comm]; congr 2; exact propext (by tauto)

private lemma isLocallyFiniteWeight_cutIntWeight (eps : ℝ) :
    IsLocallyFiniteWeight (cutIntWeight eps) := fun j ↦
  ({j - 1, j + 1} : Finset ℤ).finite_toSet.subset fun k hk ↦ Finset.mem_coe.mpr
    (by by_contra h; exact hk (cutIntWeight_eq_zero_of_notMem eps j k h))

private lemma supportGraph_cutIntWeight_eq {eps : ℝ} (heps : 0 < eps) :
    supportGraph (cutIntWeight eps) (isGraphWeight_cutIntWeight heps) =
      supportGraph intGraphWeight isGraphWeight_intGraphWeight := by
  ext j k; simp only [supportGraph_adj, cutIntWeight, intGraphWeight_def]
  by_cases h1 : |j - k| = 1 <;> simp [h1]; split_ifs <;> linarith

private lemma weightedDegree_cutIntWeight_eq (eps : ℝ) (j : ℤ) :
    weightedDegree (cutIntWeight eps) j =
      cutIntWeight eps j (j - 1) + cutIntWeight eps j (j + 1) := by
  rw [weightedDegree_def, tsum_eq_sum (cutIntWeight_eq_zero_of_notMem eps j)]
  exact Finset.sum_pair (by omega : j - 1 ≠ j + 1)

private lemma weightedDegree_cutIntWeight_bounds {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    (j : ℤ) :
    1 ≤ weightedDegree (cutIntWeight eps) j ∧
      weightedDegree (cutIntWeight eps) j ≤ 2 ∧
      (j ∉ ({-33, -32, 32, 33} : Finset ℤ) → weightedDegree (cutIntWeight eps) j = 2) := by
  rw [weightedDegree_cutIntWeight_eq eps j]
  have h1 : |j - (j - 1)| = 1 := by rw [show j - (j - 1) = 1 by ring]; norm_num
  have h2 : |j - (j + 1)| = 1 := by rw [show j - (j + 1) = -1 by ring]; norm_num
  simp only [cutIntWeight, h1, h2, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, not_or]
  split_ifs <;> refine ⟨?_, ?_, fun hj ↦ ?_⟩ <;> first | linarith | omega

private lemma intDist_ball_eq_Icc (x : ℤ) {s : ℝ} (_hs : 0 ≤ s) :
    intrinsicBall intDist x s =
      (Finset.Icc (x - Int.floor s) (x + Int.floor s) : Set ℤ) := by
  ext y
  simp only [mem_intrinsicBall, intDist_def, Finset.mem_coe, Finset.mem_Icc]
  have hcast : |(x : ℝ) - (y : ℝ)| ≤ s ↔ ((|x - y| : ℤ) : ℝ) ≤ s := by
    rw [Int.cast_abs, Int.cast_sub]
  rw [hcast, show ((|x - y| : ℤ) : ℝ) ≤ s ↔ |x - y| ≤ Int.floor s from
    ⟨fun h ↦ Int.le_floor.mpr h, fun h ↦
      (show ((|x - y| : ℤ) : ℝ) ≤ (Int.floor s : ℝ) from Int.cast_le.mpr h).trans
        (Int.floor_le s)⟩, abs_le]
  omega

private lemma subsetMeasure_cutIntWeight_ball_bounds {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    (x : ℤ) {s : ℝ} (hs : 4 ≤ s) :
    2 * s ≤ subsetMeasure (weightedDegree (cutIntWeight eps)) (intrinsicBall intDist x s) ∧
      subsetMeasure (weightedDegree (cutIntWeight eps)) (intrinsicBall intDist x s) ≤ 6 * s := by
  let N : ℤ := Int.floor s
  have hN_le : (N : ℝ) ≤ s := Int.floor_le s
  have hs_lt_N1 : s < (N : ℝ) + 1 := Int.lt_floor_add_one s
  have hN_ge : 4 ≤ N := Int.le_floor.mpr (by exact_mod_cast hs)
  let F : Finset ℤ := Finset.Icc (x - N) (x + N)
  have hball : intrinsicBall intDist x s = (F : Set ℤ) :=
    intDist_ball_eq_Icc x (by linarith only [hs])
  let m := weightedDegree (cutIntWeight eps)
  have hcard : (F.card : ℝ) = 2 * (N : ℝ) + 1 := by
    dsimp only [F]; rw [Int.card_Icc, show x + N + 1 - (x - N) = 2 * N + 1 by omega]
    exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ 2 * N + 1)).trans (by ring)
  rw [hball, subsetMeasure_coe_finset]
  refine ⟨?_, ?_⟩
  · let Bad : Finset ℤ := {-33, -32, 32, 33}
    have hpt : ∀ z : ℤ, (2 : ℝ) - (if z ∈ Bad then 1 else 0) ≤ m z := fun z ↦ by
      obtain ⟨h1, _, h2⟩ := weightedDegree_cutIntWeight_bounds heps0 heps1 z
      by_cases hz : z ∈ Bad
      · simp only [hz, ↓reduceIte]; linarith
      · simp only [hz, ↓reduceIte, sub_zero]; exact le_of_eq (h2 hz).symm
    have hsum_pt : (∑ z ∈ F, ((2 : ℝ) - (if z ∈ Bad then 1 else 0))) ≤ ∑ z ∈ F, m z :=
      Finset.sum_le_sum fun z _ ↦ hpt z
    have hbad_le : (∑ z ∈ F, (if z ∈ Bad then (1 : ℝ) else 0)) ≤ 4 := by
      rw [← Finset.sum_filter]
      have hsub : F.filter (· ∈ Bad) ⊆ Bad := fun _ h ↦ (Finset.mem_filter.mp h).2
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ zero_le_one).trans
        (by norm_num [Bad])
    have hsum_eq : ∑ z ∈ F, ((2 : ℝ) - (if z ∈ Bad then 1 else 0)) =
        2 * (F.card : ℝ) - ∑ z ∈ F, (if z ∈ Bad then (1 : ℝ) else 0) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    linarith [hsum_pt, hsum_eq, hcard, hbad_le, hs_lt_N1, hs]
  · refine (Finset.sum_le_sum fun z _ ↦
      (weightedDegree_cutIntWeight_bounds heps0 heps1 z).2.1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard]; linarith only [hN_le, hs]

/-- Genuine-carrier counterexample on $\mathbb{Z}$ with normalizing measure $m = \deg_b$
refuting the $Q(r)$-restricted formulas for $A(r)$ and $a(r)$ in `thm:FKvariable`
(`main.tex:2670–2671`) and `thm:FKlocalregclean` (`main.tex:2764–2779`) when $C(x, s)$ is
constant $200$ on $Q(r)$ and grows linearly outside $Q(r)$. -/
theorem exists_counterexample_unrepaired_Q_formula_int :
    ∃ (b : ℤ → ℤ → ℝ) (hb : IsGraphWeight b),
      let m := weightedDegree b; let ρ := combinatorialDist b hb
      let C : ℤ → ℝ → ℝ := fun _ s ↦ max 200 (6 * s)
      IsLocallyFiniteWeight b ∧ (supportGraph b hb).Connected ∧ intrinsicDiam ρ = ⊤ ∧
      (∀ R₂ : ℝ, 4 ≤ R₂ →
        OnDiagonalBound b m ρ 4 R₂
          (fun x s ↦ C x s * psiTerm b m ρ (jumpSize b ρ) (fun _ _ ↦ 1) x x s) Set.univ ∧
        VolumeDoubling m ρ 4 R₂
          (fun x s R' ↦ C x R' * phiLarge b m (jumpSize b ρ) (fun _ _ ↦ 1) x s R')
          (fun _ _ ↦ 1) Set.univ ∧
        LocalRegularity m ρ 4 R₂
          (fun x s ↦ C x s * nuTerm b m x 1) (fun _ _ ↦ 1) Set.univ) ∧
      (let C_Q := setSup (fun q : ℤ × ℝ ↦ C q.1 q.2) (spaceTimeCyl ρ 0 (Real.log 32 / 8) 32)
       let A_var := Real.exp ((2 : ℝ) ^ (19 * (1 : ℝ)) * Real.exp 1)
       let a_var := (1 / (C_Q ^ 11 * Real.log A_var)) ^ (2 / (1 : ℝ)) * (1 / A_var ^ 2)
       let A_loc := Real.exp ((2 : ℝ) ^ (19 * (1 : ℝ)) * Real.exp 1 * C_Q ^ 11)
       let C_QA := setSup (fun q : ℤ × ℝ ↦ C q.1 q.2)
         (spaceTimeCyl ρ 0 (Real.log 32 / 8) (A_loc * 32))
       let a_loc := (1 / ((2 : ℝ) ^ (18 * (1 : ℝ)) * C_QA ^ 13 * Real.log A_loc)) ^
         (2 / (1 : ℝ)) * (1 / A_loc ^ 2)
       ¬ FaberKrahn b m ρ 32 32 (fun _ _ ↦ a_var) (fun _ _ ↦ 1) {0} ∧
       ¬ FaberKrahn b m ρ 32 32 (fun _ _ ↦ a_loc) (fun _ _ ↦ 1) {0}) := by
  let C_fn : ℤ → ℝ → ℝ := fun _ s ↦ max 200 (6 * s)
  have hC_Q_eq : setSup (fun q : ℤ × ℝ ↦ C_fn q.1 q.2)
      (spaceTimeCyl intDist 0 (Real.log 32 / 8) 32) = 200 := by
    rw [setSup_def]
    have hlog_le : Real.log 32 / 8 ≤ 32 := by
      have h1 : Real.log 32 ≤ 31 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32)]
      linarith
    have himg : (fun q : ℤ × ℝ ↦ |C_fn q.1 q.2|) ''
        spaceTimeCyl intDist 0 (Real.log 32 / 8) 32 = {200} := by
      ext z; simp only [Set.mem_image, Set.mem_singleton_iff, mem_spaceTimeCyl]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨x, s⟩, ⟨_, _, hs⟩, rfl⟩
        have hcs : C_fn x s = 200 := max_eq_left (by linarith only [hs])
        rw [hcs]; norm_num
      · rintro rfl
        refine ⟨(0, 32), ⟨self_mem_intrinsicBall isIntrinsicPathMetric_int_counting.isPseudometric
          0 (by norm_num), hlog_le, le_rfl⟩, ?_⟩
        norm_num [C_fn]
    rw [himg, csSup_singleton]
  let A_var := Real.exp ((2 : ℝ) ^ (19 * (1 : ℝ)) * Real.exp 1)
  let a_var := (1 / ((200 : ℝ) ^ 11 * Real.log A_var)) ^ (2 / (1 : ℝ)) * (1 / A_var ^ 2)
  let A_loc := Real.exp ((2 : ℝ) ^ (19 * (1 : ℝ)) * Real.exp 1 * (200 : ℝ) ^ 11)
  let C_QA_val := setSup (fun q : ℤ × ℝ ↦ C_fn q.1 q.2)
    (spaceTimeCyl intDist 0 (Real.log 32 / 8) (A_loc * 32))
  let a_loc := (1 / ((2 : ℝ) ^ (18 * (1 : ℝ)) * C_QA_val ^ 13 * Real.log A_loc)) ^
    (2 / (1 : ℝ)) * (1 / A_loc ^ 2)
  have hAvar_gt : 1 < A_var := Real.one_lt_exp_iff.mpr (by positivity)
  have hAloc_gt : 1 < A_loc := Real.one_lt_exp_iff.mpr (by positivity)
  have hCQA_pos : 0 < C_QA_val := by
    have hlog_le : Real.log 32 / 8 ≤ A_loc * 32 := by
      have h1 : Real.log 32 ≤ 31 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32)]
      nlinarith only [h1, hAloc_gt]
    have hmem : (0, A_loc * 32) ∈ spaceTimeCyl intDist 0 (Real.log 32 / 8) (A_loc * 32) :=
      ⟨self_mem_intrinsicBall isIntrinsicPathMetric_int_counting.isPseudometric 0
        (by linarith only [hAloc_gt]), hlog_le, le_rfl⟩
    have hbdd : BddAbove ((fun q : ℤ × ℝ ↦ |C_fn q.1 q.2|) ''
        spaceTimeCyl intDist 0 (Real.log 32 / 8) (A_loc * 32)) := by
      refine ⟨max 200 (6 * (A_loc * 32)), ?_⟩
      rintro _ ⟨⟨x, s⟩, ⟨_, _, hs⟩, rfl⟩
      dsimp only at hs ⊢
      have hnn : 0 ≤ C_fn x s := le_trans (by norm_num) (le_max_left 200 _)
      rw [abs_of_nonneg hnn]
      exact max_le (le_max_left _ _) (le_trans (by linarith only [hs]) (le_max_right _ _))
    have hle := abs_le_setSup hbdd (f := fun q : ℤ × ℝ ↦ C_fn q.1 q.2) hmem
    have h200 : (200 : ℝ) ≤ |C_fn 0 (A_loc * 32)| :=
      (le_max_left 200 _).trans (le_abs_self _)
    linarith only [h200, hle]
  have ha_var_pos : 0 < a_var := by
    have := Real.log_pos hAvar_gt; dsimp only [a_var]; positivity
  have ha_loc_pos : 0 < a_loc := by
    have := Real.log_pos hAloc_gt; dsimp only [a_loc]; positivity
  let eps : ℝ := min 1 ((min a_var a_loc) / 64)
  have heps0 : 0 < eps := lt_min one_pos (div_pos (lt_min ha_var_pos ha_loc_pos) (by norm_num))
  have heps1 : eps ≤ 1 := min_le_left _ _
  let hb := isGraphWeight_cutIntWeight heps0
  have hfin := isLocallyFiniteWeight_cutIntWeight eps
  have hG_eq := supportGraph_cutIntWeight_eq heps0
  have hconn : (supportGraph (cutIntWeight eps) hb).Connected :=
    hG_eq ▸ connected_supportGraph_intGraphWeight
  have hρ_eq : combinatorialDist (cutIntWeight eps) hb = intDist := by
    rw [combinatorialDist_def, ← combinatorialDist_intGraphWeight, combinatorialDist_def, hG_eq]
  have hdiam_top : intrinsicDiam (combinatorialDist (cutIntWeight eps) hb) = ⊤ := by
    rw [hρ_eq, intrinsicDiam_int_eq_top]
  let m := weightedDegree (cutIntWeight eps)
  have hG : IsIntrinsicPathMetric (cutIntWeight eps) m intDist :=
    hρ_eq ▸ isIntrinsicPathMetric_normalizing hb hfin hconn
  refine ⟨cutIntWeight eps, hb, hfin, hconn, hdiam_top, fun R₂ hR₂ ↦ ?_, ?_⟩
  · have hOD : OnDiagonalBound (cutIntWeight eps) m (combinatorialDist (cutIntWeight eps) hb) 4 R₂
        (fun x s ↦ C_fn x s * psiTerm (cutIntWeight eps) m
          (combinatorialDist (cutIntWeight eps) hb)
          (jumpSize (cutIntWeight eps) (combinatorialDist (cutIntWeight eps) hb))
          (fun _ _ ↦ 1) x x s) Set.univ := by
      intro x _ t ht htIcc
      dsimp only [m]
      rw [psiTerm_weightedDegree, mul_one, hρ_eq]
      have hst4 : 4 ≤ Real.sqrt t :=
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm.trans_le (Real.sqrt_le_sqrt htIcc.1)
      have hm_ge := (weightedDegree_cutIntWeight_bounds heps0 heps1 x).1
      have hp_le : minimalHeatKernel (cutIntWeight eps) (weightedDegree (cutIntWeight eps)) t x x ≤
          1 :=
        (minimalHeatKernel_diag_le_inv hb hG.hm ht.le x).trans
          ((inv_le_one_of_one_le₀ hm_ge))
      have hmB_le := (subsetMeasure_cutIntWeight_ball_bounds heps0 heps1 x hst4).2
      have hmB_pos := subsetMeasure_intrinsicBall_pos hG x (by linarith only [hst4])
      have h6le : 6 * Real.sqrt t ≤ C_fn x (Real.sqrt t) := le_max_right 200 _
      exact hp_le.trans ((le_div_iff₀ hmB_pos).mpr (by linarith only [hmB_le, h6le]))
    have hVD : VolumeDoubling m (combinatorialDist (cutIntWeight eps) hb) 4 R₂
        (fun x s R' ↦ C_fn x R' * phiLarge (cutIntWeight eps) m
          (jumpSize (cutIntWeight eps) (combinatorialDist (cutIntWeight eps) hb))
          (fun _ _ ↦ 1) x s R') (fun _ _ ↦ 1) Set.univ := by
      intro x _ s R' hs4 hsR' _
      dsimp only [m]
      rw [phiLarge_weightedDegree, mul_one, hρ_eq, Real.rpow_one]
      have hR'4 : 4 ≤ R' := hs4.trans hsR'
      have hs_lo := (subsetMeasure_cutIntWeight_ball_bounds heps0 heps1 x hs4).1
      have hR'_hi := (subsetMeasure_cutIntWeight_ball_bounds heps0 heps1 x hR'4).2
      have hmBs_pos := subsetMeasure_intrinsicBall_pos hG x (by linarith only [hs4])
      have hC_ge : 200 ≤ C_fn x R' := le_max_left 200 _
      have h3_le : 3 * (R' / s) ≤ C_fn x R' * (R' / s) :=
        mul_le_mul_of_nonneg_right (by linarith only [hC_ge])
          (div_nonneg (by linarith only [hR'4]) (by linarith only [hs4]))
      have hdiv : subsetMeasure (weightedDegree (cutIntWeight eps)) (intrinsicBall intDist x R') /
          subsetMeasure (weightedDegree (cutIntWeight eps)) (intrinsicBall intDist x s) ≤
          3 * (R' / s) := by
        rw [div_le_iff₀ hmBs_pos]
        have hm_mul : (3 * (R' / s)) * (2 * s) = 6 * R' := by
          field_simp [(by linarith only [hs4] : s ≠ 0)]; ring
        exact hR'_hi.trans (hm_mul.symm ▸ mul_le_mul_of_nonneg_left hs_lo (by positivity))
      exact hdiv.trans h3_le
    have hLR : LocalRegularity m (combinatorialDist (cutIntWeight eps) hb) 4 R₂
        (fun x s ↦ C_fn x s * nuTerm (cutIntWeight eps) m x 1) (fun _ _ ↦ 1) Set.univ := by
      intro x _ s hs
      dsimp only [m]
      rw [nuTerm_weightedDegree, mul_one, hρ_eq, Real.rpow_one]
      have hm_ge := (weightedDegree_cutIntWeight_bounds heps0 heps1 x).1
      have hmB_le := (subsetMeasure_cutIntWeight_ball_bounds heps0 heps1 x hs.1).2
      have h6_le : 6 ≤ C_fn x s :=
        (by linarith only [hs.1] : (6 : ℝ) ≤ 6 * s).trans (le_max_right 200 _)
      exact (div_le_of_le_mul₀ (zero_le_one.trans hm_ge) (by linarith only [hs.1])
        (by nlinarith only [hmB_le, hm_ge, hs.1])).trans
        (mul_le_mul_of_nonneg_right h6_le (by linarith only [hs.1]))
    exact ⟨hOD, hVD, hLR⟩
  · rw [hρ_eq, hC_Q_eq]
    change ¬ FaberKrahn (cutIntWeight eps) m intDist 32 32 (fun _ _ ↦ a_var) (fun _ _ ↦ 1) {0} ∧
      ¬ FaberKrahn (cutIntWeight eps) m intDist 32 32 (fun _ _ ↦ a_loc) (fun _ _ ↦ 1) {0}
    let S_set : Finset ℤ := Finset.Icc (-32) 32
    let U : Set ℤ := (S_set : Set ℤ)
    have hU_eq : U = intrinsicBall intDist 0 32 := by
      rw [intDist_ball_eq_Icc 0 (by norm_num)]
      have hfl : Int.floor (32 : ℝ) = 32 := Int.floor_natCast 32
      rw [hfl]; rfl
    have hU_ne : U.Nonempty := ⟨0, by simp [U, S_set]⟩
    have hmU_ge : 64 ≤ subsetMeasure m U := by
      rw [hU_eq]
      exact (by norm_num : (64 : ℝ) ≤ 2 * 32).trans
        (subsetMeasure_cutIntWeight_ball_bounds heps0 heps1 0 (by norm_num)).1
    have hmU_pos : 0 < subsetMeasure m U := lt_of_lt_of_le (by norm_num) hmU_ge
    let φ : ℤ →₀ ℝ := Finsupp.onFinset S_set (fun z ↦ if z ∈ S_set then 1 else 0)
      (fun z hz ↦ by simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        Classical.not_not] at hz; exact hz)
    have hφ_apply : ∀ z : ℤ, φ z = if z ∈ S_set then 1 else 0 := fun z ↦ rfl
    have hφ_ne : φ ≠ 0 := fun h ↦ by
      have h0 := DFunLike.congr_fun h 0
      simp [φ, S_set] at h0
    have hφ_supp : φ.support ⊆ S_set := by
      intro z hz
      exact Finsupp.support_onFinset_subset hz
    have hnorm_eq : weightedNormSq m φ = subsetMeasure m U := by
      rw [weightedNormSq_eq_sum_of_support_subset hφ_supp]
      dsimp only [U]
      rw [subsetMeasure_coe_finset]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [hφ_apply z]; simp only [hz, ↓reduceIte]; ring
    have hlap_pair (x : ℤ) : formalLaplacian (cutIntWeight eps) φ x =
        cutIntWeight eps x (x - 1) * (φ x - φ (x - 1)) +
          cutIntWeight eps x (x + 1) * (φ x - φ (x + 1)) := by
      rw [formalLaplacian_def, tsum_eq_sum fun y hy ↦ by
        rw [cutIntWeight_eq_zero_of_notMem eps x y hy, zero_mul]]
      exact Finset.sum_pair (by omega : x - 1 ≠ x + 1)
    have hform_eq : schrodingerForm (cutIntWeight eps) 0 φ = 2 * eps := by
      rw [schrodingerForm_def, ← green_formula_finsupp hb φ φ,
        Finset.sum_subset hφ_supp (fun x _ hx ↦ by
          rw [Finsupp.notMem_support_iff.mp hx, zero_mul])]
      have hpt : ∀ x ∈ S_set, x ∉ ({-32, 32} : Finset ℤ) →
          φ x * formalSchrodinger (cutIntWeight eps) 0 φ x = 0 := fun x hxS hxB ↦ by
        rw [formalSchrodinger_zero_pot, hlap_pair]
        have hx1 : x - 1 ∈ S_set := by
          simp only [S_set, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hxS hxB ⊢
          omega
        have hx2 : x + 1 ∈ S_set := by
          simp only [S_set, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hxS hxB ⊢
          omega
        rw [hφ_apply x, hφ_apply (x - 1), hφ_apply (x + 1)]
        simp only [hxS, hx1, hx2, ↓reduceIte]; ring
      have hsubB : ({-32, 32} : Finset ℤ) ⊆ S_set := by
        simp only [S_set, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_Icc]
        omega
      rw [← Finset.sum_subset hsubB hpt,
        Finset.sum_pair (by decide : (-32 : ℤ) ≠ 32)]
      simp only [formalSchrodinger_zero_pot, hlap_pair]
      have hsub32 : (-32 : ℤ) ∈ S_set ∧ (-32 - 1 : ℤ) ∉ S_set ∧ (-32 + 1 : ℤ) ∈ S_set ∧
          (32 : ℤ) ∈ S_set ∧ (32 - 1 : ℤ) ∈ S_set ∧ (32 + 1 : ℤ) ∉ S_set := by
        simp [S_set]
      rw [hφ_apply (-32), hφ_apply (-32 - 1), hφ_apply (-32 + 1),
        hφ_apply 32, hφ_apply (32 - 1), hφ_apply (32 + 1)]
      simp only [hsub32.1, hsub32.2.1, hsub32.2.2.1, hsub32.2.2.2.1, hsub32.2.2.2.2.1,
        hsub32.2.2.2.2.2, ↓reduceIte]
      norm_num [cutIntWeight]; ring
    have heig_le : dirichletEigenvalue (cutIntWeight eps) m U ≤ eps / 32 := by
      have hdiv := dirichletEigenvalue_le_div hb hG.hm hφ_ne (Finset.coe_subset.mpr hφ_supp)
      rw [hform_eq, hnorm_eq] at hdiv
      exact hdiv.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hmU_ge).trans_eq
        (by ring))
    have hnot_fk : ∀ a0 : ℝ, eps < a0 / 32 →
        ¬ FaberKrahn (cutIntWeight eps) m intDist 32 32 (fun _ _ ↦ a0) (fun _ _ ↦ 1) {0} := by
      intro a0 ha0 hfk
      have hfk_U := hfk 0 (Set.mem_singleton 0) 32 ⟨le_rfl, le_rfl⟩ U hU_ne
        (by rw [hU_eq])
      rw [← hU_eq, div_self hmU_pos.ne', div_one, Real.one_rpow, mul_one] at hfk_U
      linarith only [heig_le, ha0, hfk_U]
    have hlt_var : eps < a_var / 32 := by
      have h1 : eps ≤ min a_var a_loc / 64 := min_le_right _ _
      have h2 : min a_var a_loc ≤ a_var := min_le_left _ _
      linarith only [h1, h2, ha_var_pos]
    have hlt_loc : eps < a_loc / 32 := by
      have h1 : eps ≤ min a_var a_loc / 64 := min_le_right _ _
      have h2 : min a_var a_loc ≤ a_loc := min_le_right _ _
      linarith only [h1, h2, ha_loc_pos]
    exact ⟨hnot_fk a_var hlt_var, hnot_fk a_loc hlt_loc⟩

/-- Refutation of the circular self-referential equation for $A(r)$ in `main.tex:533`: when
$C(x, s) = s$ on $[R, \infty)$ ($r \ge 1$), no $A \ge 1$ satisfies
$\exp(2^{19 n} e \|C\|_{Q_x(R, A r)}) \le A$. -/
theorem exists_no_fixedPoint_scaleA_linear_C {X : Type*} {ρ : X → X → ℝ} (hρ : IsPseudometric ρ)
    (o : X) {R r n : ℝ} (hr : 1 ≤ r) (hRr : R ≤ r) (hn : 0 ≤ n) :
    ¬ ∃ A : ℝ, 1 ≤ A ∧
      Real.exp ((2 : ℝ) ^ (19 * n) * Real.exp 1 *
        setSup (fun q : X × ℝ ↦ q.2) (spaceTimeCyl ρ o R (A * r))) ≤ A := by
  rintro ⟨A, hA1, hAexp⟩
  have hAr_pos : 0 ≤ A * r := by nlinarith only [hA1, hr]
  have hmem : (o, A * r) ∈ spaceTimeCyl ρ o R (A * r) :=
    ⟨self_mem_intrinsicBall hρ o hAr_pos, by nlinarith only [hA1, hr, hRr], le_rfl⟩
  have hbdd : BddAbove ((fun q : X × ℝ ↦ |q.2|) '' spaceTimeCyl ρ o R (A * r)) := by
    refine ⟨max |R| (A * r), ?_⟩
    rintro _ ⟨⟨_, s⟩, ⟨_, hsR, hsAr⟩, rfl⟩
    dsimp only at hsR hsAr ⊢
    exact abs_le.mpr ⟨by linarith [neg_abs_le R, le_max_left |R| (A * r)],
      hsAr.trans (le_max_right _ _)⟩
  have hsup_ge : A * r ≤ setSup (fun q : X × ℝ ↦ q.2) (spaceTimeCyl ρ o R (A * r)) :=
    (le_abs_self _).trans (abs_le_setSup hbdd (f := fun q : X × ℝ ↦ q.2) hmem)
  have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ (19 * n) := Real.one_le_rpow one_le_two (by linarith)
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hA_le_arg : A ≤ (2 : ℝ) ^ (19 * n) * Real.exp 1 *
      setSup (fun q : X × ℝ ↦ q.2) (spaceTimeCyl ρ o R (A * r)) := by
    have hAr_ge : A ≤ A * r := le_mul_of_one_le_right (zero_le_one.trans hA1) hr
    have hk_ge : 2 ≤ (2 : ℝ) ^ (19 * n) * Real.exp 1 := by nlinarith only [h2ge, he2]
    nlinarith only [hk_ge, hAr_ge, hsup_ge, hA1]
  have hlt : A < Real.exp ((2 : ℝ) ^ (19 * n) * Real.exp 1 *
      setSup (fun q : X × ℝ ↦ q.2) (spaceTimeCyl ρ o R (A * r))) :=
    lt_of_le_of_lt hA_le_arg (by linarith [Real.add_one_le_exp ((2 : ℝ) ^ (19 * n) * Real.exp 1 *
      setSup (fun q : X × ℝ ↦ q.2) (spaceTimeCyl ρ o R (A * r)))])
  linarith only [hAexp, hlt]

end SourceErrataCounterexamples

end Papers.arxiv_2410_11715
