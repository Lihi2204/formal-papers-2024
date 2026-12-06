module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, "On split families of Thue
   equations with linear recurrence sequences as factors", arXiv:2406.01111,
   https://arxiv.org/abs/2406.01111. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GershgorinDisc
public import PaperLib.NumberTheory.MahlerMeasure.MahlerDiscriminant
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Papers.arxiv_2406_01111.OrderRegulatorBound
public import Papers.arxiv_2406_01111.RootAsymptotics
public import TauCeti.NumberTheory.EffectiveBounds.Regulator
public import TauCeti.NumberTheory.NumberField.Global.Orders.Discriminant
public import TauCeti.NumberTheory.NumberField.Index.Discriminant
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Algebra.Module.ZLattice.AdaptedBasis
import TauCeti.Algebra.Module.ZLattice.GaugeBasis
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import TauCeti.NumberTheory.NumberField.Units.FundamentalSystem
import TauCeti.NumberTheory.NumberField.Units.Log.Ball
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic

/-!
# Gershgorin Determinant Bounds and Order Regulator Estimates

This module formalizes Section 2.2 (`thm:circletheorem`, `lem:etamatrixdet`, Theorem 7,
`cor:regulatorbound`, and `lem:regNindex`) of Tobias Hilgart, *"On split families of Thue
equations with linear recurrence sequences as factors"* (`arXiv:2406.01111v1`):

1. **Theorem 5 (`thm:circletheorem`)**: Gershgorin's circle theorem, invoked via
   `Matrix.exists_mem_gershgorinDisc_of_isRoot_charpoly` from
   `PaperLib.LinearAlgebra.Matrix.GershgorinDisc`, giving a lower bound on the modulus of
   every complex eigenvalue and hence on $|\det B_k|$.
2. **Lemma 6 (`lem:etamatrixdet`)**: for $1 \le k \le d - 1$, the $k \times k$ leading principal
   submatrix $B_k(n) = (\log|\eta_j^{(i)}(n)|)_{0 \le i, j < k}$ satisfies
   $|\det B_k(n)| = \Theta(n^k)$.
3. **Theorem 7 (Pohst 1977 / Heuberger 1999)**: for every order $\mathfrak{D}$ in a totally real
   number field $K$ of degree $d \ge 4$, $R_{\mathfrak{D}} \ge c(d)\log|d_{\mathfrak{D}}|$ for an
   explicit constant $c(d) > 0$ depending only on $d$, proved unconditionally from Minkowski's
   second theorem, the explicit unit height gap, and Silverman's index–discriminant bound.
4. **Corollary 8 (`cor:regulatorbound`) & Lemma 9 (`lem:regNindex`)**: for the order
   $\mathcal{O}_n = \mathbb{Z}[\alpha^{(0)}]$ of $K_n$ and the subgroup
   $G_n = \langle -1, \eta_0^{(0)}, \dots, \eta_{d-2}^{(0)} \rangle \le \mathcal{O}_n^\times$,
   we have $R_{\mathcal{O}_n} = \Omega(n)$, $R_{G_n} = \Theta(n^{d-1})$, and
   $I_n = [\mathcal{O}_n^\times : G_n] = R_{G_n} / R_{\mathcal{O}_n} = O(n^{d-2})$.
-/

@[expose] public section

open Filter MeasureTheory Module NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem Polynomial TauCeti.GlobalNumberFields
open TauCeti.NumberField TauCeti.NumberField.Units
open scoped BigOperators NumberField

namespace Papers.arxiv_2406_01111

/-! ### Theorem 5 (`thm:circletheorem`): Gershgorin's Circle Theorem and Determinant Bounds -/

/-- **Theorem 5 (`thm:circletheorem`)**: every root $\mu \in \mathbb{C}$ of the characteristic
polynomial of a complex $k \times k$ matrix $A$ lies in at least one row Gershgorin disc
$\{z \in \mathbb{C} : \|z - A_{ii}\| \le \sum_{j \ne i} \|A_{ij}\|\}$. -/
theorem gershgorin_circle_theorem {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) {μ : ℂ}
    (hμ : A.charpoly.IsRoot μ) :
    ∃ i : Fin k, ‖μ - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinDisc_of_isRoot_charpoly hμ
  rw [Matrix.mem_gershgorinDisc_iff, Matrix.offDiagRowSum_def] at hi
  exact ⟨i, hi⟩

/-- For a real $k \times k$ matrix $M$, every complex root $\mu$ of the characteristic polynomial
of $M$ satisfies $\|\mu\| \ge |M_{ii}| - \sum_{j \ne i} |M_{ij}|$ for some $i \in \text{Fin } k$. -/
theorem abs_isRoot_charpoly_ge_sub_offDiagRowSum {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    {μ : ℂ} (hμ : (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ) :
    ∃ i : Fin k, |M i i| - (∑ j ∈ Finset.univ.erase i, |M i j|) ≤ ‖μ‖ := by
  obtain ⟨i, hi⟩ := gershgorin_circle_theorem (M.map (algebraMap ℝ ℂ)) hμ
  refine ⟨i, ?_⟩
  have hdiag : ‖(M.map (algebraMap ℝ ℂ)) i i‖ = |M i i| := by
    simp [Complex.norm_real, Real.norm_eq_abs]
  have hoff : ∑ j ∈ Finset.univ.erase i, ‖(M.map (algebraMap ℝ ℂ)) i j‖ =
      ∑ j ∈ Finset.univ.erase i, |M i j| := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Complex.norm_real, Real.norm_eq_abs]
  have htri : ‖(M.map (algebraMap ℝ ℂ)) i i‖ - ‖μ - (M.map (algebraMap ℝ ℂ)) i i‖ ≤ ‖μ‖ := by
    have h := norm_sub_norm_le ((M.map (algebraMap ℝ ℂ)) i i)
      ((M.map (algebraMap ℝ ℂ)) i i - μ)
    rw [sub_sub_cancel, norm_sub_rev] at h
    exact h
  rw [hdiag] at htri
  rw [hoff] at hi
  linarith

/-- If every complex eigenvalue $\mu$ of a real $k \times k$ matrix $M$ satisfies $\|\mu\| \ge B$
for some $B \ge 0$, then $|\det M| \ge B^k$. -/
theorem abs_det_ge_of_forall_isRoot_charpoly_ge {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hroots : ∀ μ : ℂ, (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → B ≤ ‖μ‖) :
    B ^ k ≤ |M.det| := by
  let A : Matrix (Fin k) (Fin k) ℂ := M.map (algebraMap ℝ ℂ)
  have hsplit : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
  have hdet_prod : A.det = A.charpoly.roots.prod :=
    Matrix.det_eq_prod_roots_charpoly_of_splits hsplit
  have hnorm_det : ‖A.det‖ = |M.det| := by
    have hmap : A.det = algebraMap ℝ ℂ M.det := by
      simpa [A] using (RingHom.map_det (algebraMap ℝ ℂ) M).symm
    rw [hmap]
    simp [Complex.norm_real, Real.norm_eq_abs]
  have hcard : A.charpoly.roots.card = k := by
    rw [← hsplit.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
    simp
  have hnorm_prod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]
  have hmult_le : ∀ s : Multiset ℂ, (∀ μ ∈ s, B ≤ ‖μ‖) →
      (s.map fun _ ↦ B).prod ≤ (s.map norm).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      simp only [Multiset.map_cons, Multiset.prod_cons]
      refine mul_le_mul (hs a (Multiset.mem_cons_self _ _))
        (ih fun μ hμ ↦ hs μ (Multiset.mem_cons_of_mem hμ))
        (Multiset.prod_nonneg fun x hx ↦ ?_) (le_trans hB (hs a (Multiset.mem_cons_self _ _)))
      obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx
      exact hB
  rw [← hnorm_det, hdet_prod, hnorm_prod]
  calc B ^ k
      = B ^ A.charpoly.roots.card := congrArg (B ^ ·) hcard.symm
    _ = (A.charpoly.roots.map fun _ ↦ B).prod := by simp
    _ ≤ (A.charpoly.roots.map norm).prod :=
        hmult_le _ fun μ hμ ↦ hroots μ (Polynomial.isRoot_of_mem_roots hμ)

/-- Leibniz upper bound: if every entry of a $k \times k$ real matrix sequence $M(n)$ is
$O(f(n))$ with $f(n) \ge 0$, then $\det M(n) = O(f(n)^k)$. -/
theorem abs_det_isBigO_pow {k : ℕ} (M : ℕ → Matrix (Fin k) (Fin k) ℝ)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hent : ∀ i j : Fin k, IsBigOSeq (fun n ↦ M n i j) f) :
    IsBigOSeq (fun n ↦ (M n).det) (fun n ↦ (f n) ^ k) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exact ⟨1, zero_lt_one, 0, fun _ _ ↦ by simp⟩
  have hne_pair : Nonempty (Fin k × Fin k) := ⟨(⟨0, hk_pos⟩, ⟨0, hk_pos⟩)⟩
  choose c hc n₀ hn₀ using hent
  let cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : Fin k × Fin k ↦ c p.1 p.2)
  let C : ℝ := 1 + cmax
  let N₀ : ℕ := Finset.univ.sup fun p : Fin k × Fin k ↦ n₀ p.1 p.2
  have hC_pos : 0 < C := by
    have h0 : 0 ≤ cmax :=
      le_trans (hc ⟨0, hk_pos⟩ ⟨0, hk_pos⟩).le
        (Finset.le_sup' (fun q : Fin k × Fin k ↦ c q.1 q.2)
          (Finset.mem_univ (⟨0, hk_pos⟩, ⟨0, hk_pos⟩)))
    dsimp [C]
    linarith
  refine ⟨(k.factorial : ℝ) * C ^ k, by positivity, N₀, fun n hn ↦ ?_⟩
  dsimp only
  rw [Matrix.det_apply]
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
      |Equiv.Perm.sign σ • ∏ i : Fin k, M n (σ i) i| ≤ C ^ k * (f n) ^ k := by
    intro σ _
    rw [Units.smul_def, zsmul_eq_mul]
    rw [abs_mul, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul, Finset.abs_prod]
    calc ∏ i : Fin k, |M n (σ i) i|
        ≤ ∏ _i : Fin k, (C * f n) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
          have hni : n₀ (σ i) i ≤ n :=
            (Finset.le_sup (f := fun p : Fin k × Fin k ↦ n₀ p.1 p.2)
              (Finset.mem_univ (σ i, i))).trans hn
          have h1 := hn₀ (σ i) i n hni
          dsimp only at h1
          have hci : c (σ i) i ≤ C := by
            have hle : c (σ i) i ≤ cmax :=
              Finset.le_sup' (fun q : Fin k × Fin k ↦ c q.1 q.2) (Finset.mem_univ (σ i, i))
            dsimp [C]; linarith
          exact h1.trans (mul_le_mul_of_nonneg_right hci (hf n))
      _ = (C * f n) ^ k := by simp
      _ = C ^ k * (f n) ^ k := mul_pow C (f n) k
  calc |∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, M n (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin k), |Equiv.Perm.sign σ • ∏ i : Fin k, M n (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))), C ^ k * (f n) ^ k :=
        Finset.sum_le_sum hterm
    _ = (k.factorial : ℝ) * C ^ k * (f n) ^ k := by
        simp [Fintype.card_perm, Fintype.card_fin, mul_assoc]

/-! ### Lemma 6 (`lem:etamatrixdet`): Determinant Asymptotics for $B_k$ -/

namespace SplitRecurrenceFamily

variable {d : ℕ} (F : SplitRecurrenceFamily d)

/-- The $k \times k$ leading principal submatrix
$B_k(n) = (\log|\eta_j^{(i)}(n)|)_{0 \le i, j < k}$ for $k \le d$. -/
noncomputable def etaLogSubmatrix (n k : ℕ) (hk : k ≤ d) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun (i j : Fin k) ↦
    Real.log |F.eta n ⟨i.1, lt_of_lt_of_le i.2 hk⟩ ⟨j.1, lt_of_lt_of_le j.2 hk⟩|

theorem etaLogSubmatrix_def (n k : ℕ) (hk : k ≤ d) :
    F.etaLogSubmatrix n k hk =
      Matrix.of fun (i j : Fin k) ↦ Real.log |F.eta n ⟨i.1, lt_of_lt_of_le i.2 hk⟩
        ⟨j.1, lt_of_lt_of_le j.2 hk⟩| := rfl

/-- For $n \ge \text{rootThreshold}$ and $i \ne j$, $|\eta_j^{(i)}(n)| \ge 3/4 > e^{-1}$, so
$\log|\eta_j^{(i)}(n)| \ge -1$. -/
theorem neg_one_le_log_abs_eta_of_ne {n : ℕ} (hn : F.rootThreshold ≤ n)
    {i j : Fin d} (hij : i ≠ j) :
    -1 ≤ Real.log |F.eta n i j| := by
  have hG_ne : F.G i n ≠ F.G j n := fun h ↦ hij ((F.rootThreshold_spec hn).1 h)
  have hG1 : (1 : ℝ) ≤ |(F.G i n : ℝ) - (F.G j n : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hG_ne)
  have hi := F.abs_approxRoot_sub_G_le hn i
  have hlo : (3 / 4 : ℝ) ≤ |F.eta n i j| := by
    have heq : F.eta n i j =
        ((F.G i n : ℝ) - (F.G j n : ℝ)) + (F.approxRoot n i - (F.G i n : ℝ)) := by
      rw [eta_def]; ring
    rw [heq]
    have htri := abs_sub_abs_le_abs_sub ((F.G i n : ℝ) - (F.G j n : ℝ))
      (-((F.approxRoot n i - (F.G i n : ℝ))))
    rw [sub_neg_eq_add, abs_neg] at htri
    linarith
  have hexp_neg1 : Real.exp (-1) ≤ 3 / 4 := by
    rw [Real.exp_neg]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two h2
    linarith
  rw [← Real.log_exp (-1)]
  exact Real.log_le_log (Real.exp_pos _) (hexp_neg1.trans hlo)

/-- Off-diagonal entry bound: for $i \ne j$, $\log|\eta_j^{(i)}(n)| = O(n)$. -/
theorem log_abs_eta_offDiag_isBigO {i j : Fin d} (hij : i ≠ j) :
    IsBigOSeq (fun n ↦ Real.log |F.eta n i j|) (fun n ↦ (n : ℝ)) := by
  obtain ⟨cO, hcO, nO, hnO⟩ := (F.eta_offDiag_isBigTheta hij).1
  have hbase_pos : 0 < if ({i.1, j.1} : Set ℕ) = {d - 2, d - 1} then |F.δLast|
      else max (F.γ i) (F.γ j) := by
    have hd := F.hd
    split_ifs
    · exact F.abs_δLast_pos
    · have h0_nn : 0 ≤ F.γ ⟨0, by omega⟩ := F.γ_nonneg _
      by_cases hi0 : i.1 = 0
      · have hj1 : 1 ≤ j.1 := by
          have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          omega
        have hlt : F.γ ⟨0, by omega⟩ < F.γ ⟨1, by omega⟩ :=
          F.γ_lt_of_lt_of_lt_sub_two (by simp) (by simp; omega)
        have hle : F.γ ⟨1, by omega⟩ ≤ F.γ j := F.γ_monotone (Fin.mk_le_mk.mpr hj1)
        exact lt_of_le_of_lt h0_nn (lt_of_lt_of_le hlt (hle.trans (le_max_right _ _)))
      · have hlt : F.γ ⟨0, by omega⟩ < F.γ ⟨1, by omega⟩ :=
          F.γ_lt_of_lt_of_lt_sub_two (by simp) (by simp; omega)
        have hle : F.γ ⟨1, by omega⟩ ≤ F.γ i := F.γ_monotone (Fin.mk_le_mk.mpr (by omega))
        exact lt_of_le_of_lt h0_nn (lt_of_lt_of_le hlt (hle.trans (le_max_left _ _)))
  set B : ℝ := if ({i.1, j.1} : Set ℕ) = {d - 2, d - 1} then |F.δLast| else max (F.γ i) (F.γ j)
  let C : ℝ := |Real.log cO| + |Real.log B| + 1
  refine ⟨C, by positivity, max (max F.rootThreshold nO) 1, fun n hn ↦ ?_⟩
  dsimp only
  have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn_nO : nO ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn_1 : 1 ≤ n := le_of_max_le_right hn
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_1
  have h1 := hnO n hn_nO
  dsimp only at h1
  have hpos : 0 < |F.eta n i j| := abs_pos.mpr (F.eta_ne_zero hn_rt i j)
  have hlog_le : Real.log |F.eta n i j| ≤ Real.log cO + (n : ℝ) * Real.log B := by
    calc Real.log |F.eta n i j|
        ≤ Real.log (cO * B ^ n) := Real.log_le_log hpos h1
      _ = Real.log cO + Real.log (B ^ n) := Real.log_mul hcO.ne' (pow_pos hbase_pos n).ne'
      _ = Real.log cO + (n : ℝ) * Real.log B := by rw [Real.log_pow]
  have hlog_ge : -1 ≤ Real.log |F.eta n i j| := F.neg_one_le_log_abs_eta_of_ne hn_rt hij
  have hlogc : Real.log cO ≤ |Real.log cO| := le_abs_self _
  have hlogB : Real.log B ≤ |Real.log B| := le_abs_self _
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · dsimp [C]; nlinarith [abs_nonneg (Real.log cO), abs_nonneg (Real.log B)]
  · dsimp [C]; nlinarith [abs_nonneg (Real.log cO), abs_nonneg (Real.log B)]

/-- Every entry $\log|\eta_j^{(i)}(n)|$ is $O(n)$ for all $i, j \in \text{Fin } d$. -/
theorem log_abs_eta_isBigO (i j : Fin d) :
    IsBigOSeq (fun n ↦ Real.log |F.eta n i j|) (fun n ↦ (n : ℝ)) := by
  by_cases hij : i = j
  · subst hij
    have hoff : ∀ k ∈ Finset.univ.erase i,
        IsBigOSeq (fun n ↦ -Real.log |F.eta n i k|) (fun n ↦ (n : ℝ)) := by
      intro k hk
      obtain ⟨c, hc, n₀, hn₀⟩ := F.log_abs_eta_offDiag_isBigO (Finset.mem_erase.mp hk).1.symm
      refine ⟨c, hc, n₀, fun n hn ↦ ?_⟩
      dsimp only
      rw [abs_neg]
      exact hn₀ n hn
    have hsum_gen : ∀ s : Finset (Fin d),
        (∀ k ∈ s, IsBigOSeq (fun n ↦ -Real.log |F.eta n i k|) (fun n ↦ (n : ℝ))) →
        IsBigOSeq (fun n ↦ ∑ k ∈ s, -Real.log |F.eta n i k|) (fun n ↦ (n : ℝ)) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨1, zero_lt_one, 0, fun _ _ ↦ by simp⟩
      | @insert a s ha ih =>
        intro hs
        have heq : (fun n ↦ ∑ k ∈ insert a s, -Real.log |F.eta n i k|) =
            fun n ↦ (-Real.log |F.eta n i a|) + ∑ k ∈ s, -Real.log |F.eta n i k| := by
          ext n; rw [Finset.sum_insert ha]
        rw [heq]
        exact (hs a (Finset.mem_insert_self a s)).add
          (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
    obtain ⟨c, hc, n₀, hn₀⟩ := hsum_gen (Finset.univ.erase i) hoff
    refine ⟨c, hc, max F.rootThreshold n₀, fun n hn ↦ ?_⟩
    dsimp only
    have hprod := F.sum_log_abs_eta_eq_zero (le_of_max_le_left hn) i
    have heq : Real.log |F.eta n i i| = ∑ k ∈ Finset.univ.erase i, -Real.log |F.eta n i k| := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun k ↦ Real.log |F.eta n i k|)
        (Finset.mem_univ i)
      rw [Finset.sum_neg_distrib]
      linarith
    rw [heq]
    exact hn₀ n (le_of_max_le_right hn)
  · exact F.log_abs_eta_offDiag_isBigO hij

private theorem lem_etamatrixdet_le_sub_two {k : ℕ} (hk1 : 1 ≤ k) (hk_lt : k ≤ d - 2) :
    IsBigThetaSeq (fun n ↦ (F.etaLogSubmatrix n k (by have := F.hd; omega)).det)
      (fun n ↦ (n : ℝ) ^ k) := by
  have hd := F.hd
  refine ⟨?_, ?_⟩
  · exact abs_det_isBigO_pow (fun n ↦ F.etaLogSubmatrix n k (by omega))
      (fun n ↦ (n : ℝ)) (fun n ↦ Nat.cast_nonneg n)
      fun i j ↦ F.log_abs_eta_isBigO ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩
        ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩
  · let lastIdx : Fin d := ⟨d - 1, by omega⟩
    have hlast_log : ∀ r : Fin k,
        ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
          c * (n : ℝ) ≤ Real.log |F.eta n ⟨r.1, by omega⟩ lastIdx| := by
      intro r
      let ri : Fin d := ⟨r.1, by omega⟩
      have hne : ri ≠ lastIdx := by
        intro h; have := congrArg Fin.val h; dsimp [ri, lastIdx] at this; omega
      obtain ⟨cΩ, hcΩ, nΩ, hnΩ⟩ := (F.eta_offDiag_isBigTheta hne).2
      have hnot_pair : ({ri.1, lastIdx.1} : Set ℕ) ≠ {d - 2, d - 1} := by
        intro h
        have hm : ri.1 ∈ ({d - 2, d - 1} : Set ℕ) := h ▸ Set.mem_insert ri.1 _
        simp [ri] at hm; omega
      set B : ℝ := if ({ri.1, lastIdx.1} : Set ℕ) = {d - 2, d - 1} then |F.δLast|
        else max (F.γ ri) (F.γ lastIdx)
      have hB_gt1 : 1 < B := by
        dsimp [B]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_pair]
        exact lt_of_lt_of_le F.one_le_anteRoot_and_one_lt_topRoot.2 (le_max_right _ _)
      have hlogB_pos : 0 < Real.log B := Real.log_pos hB_gt1
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt (2 * |Real.log cΩ| / Real.log B + 1)
      refine ⟨Real.log B / 2, half_pos hlogB_pos, max (max F.rootThreshold nΩ) (max n₁ 1),
        fun n hn ↦ ?_⟩
      have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
      have hn_nΩ : nΩ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
      have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
      have hge := hnΩ n hn_nΩ
      have hB_pos : 0 < B := zero_lt_one.trans hB_gt1
      have hpos : 0 < cΩ * B ^ n := mul_pos hcΩ (pow_pos hB_pos n)
      have hlog : Real.log cΩ + (n : ℝ) * Real.log B ≤ Real.log |F.eta n ri lastIdx| := by
        calc Real.log cΩ + (n : ℝ) * Real.log B
            = Real.log (cΩ * B ^ n) := by
                rw [Real.log_mul hcΩ.ne' (pow_pos hB_pos n).ne', Real.log_pow]
          _ ≤ Real.log |F.eta n ri lastIdx| := Real.log_le_log hpos hge
      have hn1_real : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_n1
      have hlogc_ge : -|Real.log cΩ| ≤ Real.log cΩ := neg_abs_le _
      have hmul_gt : 2 * |Real.log cΩ| < (n : ℝ) * Real.log B := by
        have hstep : 2 * |Real.log cΩ| / Real.log B < (n : ℝ) := by linarith
        exact (div_lt_iff₀ hlogB_pos).mp hstep
      linarith
    have hne_k : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    choose cr hcr nr hnr using hlast_log
    let cMin : ℝ := Finset.univ.inf' hne_k cr
    have hcMin_pos : 0 < cMin := (Finset.lt_inf'_iff hne_k).mpr fun r _ ↦ hcr r
    let N_nr : ℕ := Finset.univ.sup nr
    obtain ⟨N_d, hNd⟩ := exists_nat_gt (6 * (d : ℝ) / cMin + 1)
    refine ⟨(cMin / 2) ^ k, pow_pos (half_pos hcMin_pos) k,
      max (max F.rootThreshold N_nr) N_d, fun n hn ↦ ?_⟩
    dsimp only
    have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
    have hn_nr : N_nr ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
    have hn_Nd : N_d ≤ n := le_of_max_le_right hn
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [← mul_pow]
    refine abs_det_ge_of_forall_isRoot_charpoly_ge (F.etaLogSubmatrix n k (by omega))
      (by positivity) fun μ hμ ↦ ?_
    obtain ⟨r, hr⟩ := abs_isRoot_charpoly_ge_sub_offDiagRowSum
      (F.etaLogSubmatrix n k (by omega)) hμ
    let ri : Fin d := ⟨r.1, by omega⟩
    have hdiag_ge : -Real.log (abs (F.eta n ri ri)) ≤ abs (Real.log (abs (F.eta n ri ri))) :=
      neg_le_abs _
    have hsum0 := F.sum_log_abs_eta_eq_zero hn_rt ri
    have hneg_diag : -Real.log (abs (F.eta n ri ri)) =
        ∑ m ∈ Finset.univ.erase ri, Real.log (abs (F.eta n ri m)) := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun m ↦ Real.log (abs (F.eta n ri m)))
        (Finset.mem_univ ri)
      linarith
    let emb : Fin k ↪ Fin d := ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    let S_in : Finset (Fin d) := (Finset.univ.erase r).map emb
    have hS_sub : S_in ⊆ Finset.univ.erase ri := by
      intro m hm
      rcases Finset.mem_map.mp hm with ⟨j, hj, rfl⟩
      rw [Finset.mem_erase] at hj ⊢
      refine ⟨fun h ↦ hj.1 (Fin.ext (Fin.mk.inj h)), Finset.mem_univ _⟩
    have hsum_split : ∑ m ∈ Finset.univ.erase ri, Real.log (abs (F.eta n ri m)) =
        (∑ m ∈ S_in, Real.log (abs (F.eta n ri m))) +
        (∑ m ∈ (Finset.univ.erase ri) \ S_in, Real.log (abs (F.eta n ri m))) := by
      rw [← Finset.sum_sdiff hS_sub, add_comm]
    have hSin_eq : ∑ m ∈ S_in, Real.log (abs (F.eta n ri m)) =
        ∑ j ∈ Finset.univ.erase r, Real.log (abs (F.eta n ri ⟨j.1, by omega⟩)) := by
      rw [Finset.sum_map]
      rfl
    have hdiff_in :
        (∑ j ∈ Finset.univ.erase r, Real.log (abs (F.eta n ri ⟨j.1, by omega⟩))) -
        (∑ j ∈ Finset.univ.erase r, abs (Real.log (abs (F.eta n ri ⟨j.1, by omega⟩)))) ≥
        -2 * (d : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      have hterm_ge : ∀ j ∈ Finset.univ.erase r,
          (-2 : ℝ) ≤
            Real.log (abs (F.eta n ri ⟨j.1, by omega⟩)) -
              abs (Real.log (abs (F.eta n ri ⟨j.1, by omega⟩))) := by
        intro j hj
        have hne : ri ≠ ⟨j.1, by omega⟩ := by
          intro h; exact (Finset.mem_erase.mp hj).1 (Fin.ext (Fin.mk.inj h)).symm
        have h1 := F.neg_one_le_log_abs_eta_of_ne hn_rt hne
        rcases le_total 0 (Real.log (abs (F.eta n ri ⟨j.1, by omega⟩))) with hp | hn_log
        · rw [abs_of_nonneg hp]; linarith
        · rw [abs_of_nonpos hn_log]; linarith
      calc (-2 : ℝ) * (d : ℝ)
          ≤ (-2 : ℝ) * ((Finset.univ.erase r).card : ℝ) := by
            have hc : ((Finset.univ.erase r).card : ℝ) ≤ (d : ℝ) := by
              exact_mod_cast (Finset.card_le_univ _).trans (by simp; omega)
            nlinarith
        _ = ∑ _j ∈ Finset.univ.erase r, (-2 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ j ∈ Finset.univ.erase r,
              (Real.log (abs (F.eta n ri ⟨j.1, by omega⟩)) -
                abs (Real.log (abs (F.eta n ri ⟨j.1, by omega⟩)))) :=
            Finset.sum_le_sum hterm_ge
    have hlast_mem : lastIdx ∈ (Finset.univ.erase ri) \ S_in := by
      rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_map]
      refine ⟨⟨fun h ↦ by have := congrArg Fin.val h; dsimp [ri, lastIdx] at this; omega,
        Finset.mem_univ _⟩, ?_⟩
      rintro ⟨j, _, hj⟩
      have := congrArg Fin.val hj
      have hj2 := j.2
      change j.1 = d - 1 at this
      omega
    have hrest_ge :
        Real.log (abs (F.eta n ri lastIdx)) - (d : ℝ) ≤
          ∑ m ∈ (Finset.univ.erase ri) \ S_in, Real.log (abs (F.eta n ri m)) := by
      have hsplit := Finset.add_sum_erase ((Finset.univ.erase ri) \ S_in)
        (fun m ↦ Real.log (abs (F.eta n ri m))) hlast_mem
      have hother : ∑ m ∈ ((Finset.univ.erase ri) \ S_in).erase lastIdx,
          Real.log (abs (F.eta n ri m)) ≥ -(d : ℝ) := by
        have hterm : ∀ m ∈ ((Finset.univ.erase ri) \ S_in).erase lastIdx,
            (-1 : ℝ) ≤ Real.log (abs (F.eta n ri m)) := by
          intro m hm
          have hne : ri ≠ m := (Finset.mem_erase.mp (Finset.mem_sdiff.mp
            (Finset.mem_erase.mp hm).2).1).1.symm
          exact F.neg_one_le_log_abs_eta_of_ne hn_rt hne
        calc -(d : ℝ)
            ≤ (-1 : ℝ) * ((((Finset.univ.erase ri) \ S_in).erase lastIdx).card : ℝ) := by
              have hc : ((((Finset.univ.erase ri) \ S_in).erase lastIdx).card : ℝ) ≤ (d : ℝ) := by
                exact_mod_cast (Finset.card_le_univ _).trans (by simp)
              nlinarith
          _ = ∑ _m ∈ ((Finset.univ.erase ri) \ S_in).erase lastIdx, (-1 : ℝ) := by
              simp [mul_comm]
          _ ≤ ∑ m ∈ ((Finset.univ.erase ri) \ S_in).erase lastIdx,
                Real.log (abs (F.eta n ri m)) :=
              Finset.sum_le_sum hterm
      linarith
    have hlast_ge : cMin * (n : ℝ) ≤ Real.log (abs (F.eta n ri lastIdx)) := by
      have hnr_le : nr r ≤ n := (Finset.le_sup (Finset.mem_univ r)).trans hn_nr
      have h1 := hnr r n hnr_le
      have hc_le : cMin ≤ cr r := Finset.inf'_le cr (Finset.mem_univ r)
      exact (mul_le_mul_of_nonneg_right hc_le hn_nonneg).trans h1
    have hNd_real : 6 * (d : ℝ) / cMin < (n : ℝ) := by
      have : (N_d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_Nd
      linarith
    have h6d_lt : 6 * (d : ℝ) < cMin * (n : ℝ) := by
      have h1 := (div_lt_iff₀ hcMin_pos).mp hNd_real
      linarith [mul_comm cMin (n : ℝ)]
    have hsub_eq : abs ((F.etaLogSubmatrix n k (by omega)) r r) -
        ∑ j ∈ Finset.univ.erase r, abs ((F.etaLogSubmatrix n k (by omega)) r j) =
        abs (Real.log (abs (F.eta n ri ri))) -
        ∑ j ∈ Finset.univ.erase r, abs (Real.log (abs (F.eta n ri ⟨j.1, by omega⟩))) := rfl
    rw [hneg_diag, hsum_split, hSin_eq] at hdiag_ge
    linarith

/-- **Lemma 6 (`lem:etamatrixdet`)**: for every $1 \le k \le d - 1$, the $k \times k$ leading
principal submatrix $B_k(n) = (\log|\eta_j^{(i)}(n)|)_{0 \le i, j < k}$ satisfies
$|\det B_k(n)| = \Theta(n^k)$. -/
theorem lem_etamatrixdet {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d - 1) :
    IsBigThetaSeq (fun n ↦ (F.etaLogSubmatrix n k (by omega)).det) (fun n ↦ (n : ℝ) ^ k) := by
  have hd := F.hd
  by_cases hk_lt : k ≤ d - 2
  · exact F.lem_etamatrixdet_le_sub_two hk1 hk_lt
  · have hk_eq : k = d - 1 := by omega
    subst hk_eq
    refine ⟨?_, ?_⟩
    · exact abs_det_isBigO_pow (fun n ↦ F.etaLogSubmatrix n (d - 1) (by omega))
        (fun n ↦ (n : ℝ)) (fun n ↦ Nat.cast_nonneg n)
        fun i j ↦ F.log_abs_eta_isBigO ⟨i.1, lt_of_lt_of_le i.2 (by omega)⟩
          ⟨j.1, lt_of_lt_of_le j.2 (by omega)⟩
    · let d2 : ℕ := d - 2
      have hd2_1 : 1 ≤ d2 := by dsimp [d2]; omega
      have hd2_lt : d2 ≤ d - 2 := le_rfl
      obtain ⟨_, ⟨cSub, hcSub, nSub, hnSub⟩⟩ := F.lem_etamatrixdet_le_sub_two hd2_1 hd2_lt
      let iLast : Fin d := ⟨d - 1, by omega⟩
      let iPen : Fin d := ⟨d - 2, by omega⟩
      have htop_gt1 : 1 < F.topRoot := F.one_le_anteRoot_and_one_lt_topRoot.2
      have hδ_pos : 0 < |F.δLast| := F.abs_δLast_pos
      have hlog_prod_pos : 0 < Real.log F.topRoot + Real.log |F.δLast| := by
        rw [← Real.log_mul (zero_lt_one.trans htop_gt1).ne' hδ_pos.ne']
        exact Real.log_pos F.one_lt_topRoot_mul_abs_δLast
      have hlog_top_pos : 0 < Real.log F.topRoot := Real.log_pos htop_gt1
      have hrow_pen_diff_O1 : ∀ r : Fin (d - 2),
          ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
            abs (Real.log |F.eta n ⟨r.1, by omega⟩ iPen| -
              Real.log |F.eta n ⟨r.1, by omega⟩ iLast|) ≤ C := by
        intro r
        let ri : Fin d := ⟨r.1, by omega⟩
        have hnePen : ri ≠ iPen := by
          intro h; have := congrArg Fin.val h; dsimp [ri, iPen] at this; omega
        have hneLast : ri ≠ iLast := by
          intro h; have := congrArg Fin.val h; dsimp [ri, iLast] at this; omega
        have hnotPen : ({ri.1, iPen.1} : Set ℕ) ≠ {d - 2, d - 1} := by
          intro h; have hm : ri.1 ∈ ({d - 2, d - 1} : Set ℕ) := h ▸ Set.mem_insert ri.1 _
          simp [ri] at hm; omega
        have hnotLast : ({ri.1, iLast.1} : Set ℕ) ≠ {d - 2, d - 1} := by
          intro h; have hm : ri.1 ∈ ({d - 2, d - 1} : Set ℕ) := h ▸ Set.mem_insert ri.1 _
          simp [ri] at hm; omega
        obtain ⟨⟨cO1, hcO1, nO1, hnO1⟩, ⟨cΩ1, hcΩ1, nΩ1, hnΩ1⟩⟩ :=
          F.eta_offDiag_isBigTheta hnePen
        obtain ⟨⟨cO2, hcO2, nO2, hnO2⟩, ⟨cΩ2, hcΩ2, nΩ2, hnΩ2⟩⟩ :=
          F.eta_offDiag_isBigTheta hneLast
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotPen] at hnO1 hnΩ1
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotLast] at hnO2 hnΩ2
        have hmax1 : max (F.γ ri) (F.γ iPen) = F.topRoot := by
          have heq : F.γ iPen = F.topRoot := F.γ_penult_eq_last
          rw [heq]
          exact max_eq_right (heq ▸ F.γ_monotone (Fin.mk_le_mk.mpr (by omega)))
        have hmax2 : max (F.γ ri) (F.γ iLast) = F.topRoot :=
          max_eq_right (F.γ_monotone (Fin.mk_le_mk.mpr (by omega)))
        rw [hmax1] at hnO1 hnΩ1
        rw [hmax2] at hnO2 hnΩ2
        let C : ℝ := |Real.log cO1| + |Real.log cΩ1| + |Real.log cO2| + |Real.log cΩ2| + 1
        refine ⟨C, by positivity, max (max F.rootThreshold (max nO1 nΩ1)) (max nO2 nΩ2),
          fun n hn ↦ ?_⟩
        have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
        have hn1O : nO1 ≤ n := le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_of_max_le_left hn))
        have hn1Ω : nΩ1 ≤ n := le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_of_max_le_left hn))
        have hn2O : nO2 ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
        have hn2Ω : nΩ2 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
        have hpos1 : 0 < |F.eta n ri iPen| := abs_pos.mpr (F.eta_ne_zero hn_rt ri iPen)
        have hpos2 : 0 < |F.eta n ri iLast| := abs_pos.mpr (F.eta_ne_zero hn_rt ri iLast)
        have htop_pos : 0 < F.topRoot := F.topRoot_pos
        have h1O := hnO1 n hn1O; have h1Ω := hnΩ1 n hn1Ω
        have h2O := hnO2 n hn2O; have h2Ω := hnΩ2 n hn2Ω
        dsimp only at h1O h1Ω h2O h2Ω
        have hl1_hi :
            Real.log |F.eta n ri iPen| ≤ Real.log cO1 + (n : ℝ) * Real.log F.topRoot := by
          calc Real.log |F.eta n ri iPen| ≤ Real.log (cO1 * F.topRoot ^ n) :=
                Real.log_le_log hpos1 h1O
            _ = Real.log cO1 + (n : ℝ) * Real.log F.topRoot := by
                rw [Real.log_mul hcO1.ne' (pow_pos htop_pos n).ne', Real.log_pow]
        have hl1_lo :
            Real.log cΩ1 + (n : ℝ) * Real.log F.topRoot ≤ Real.log |F.eta n ri iPen| := by
          calc Real.log cΩ1 + (n : ℝ) * Real.log F.topRoot
              = Real.log (cΩ1 * F.topRoot ^ n) := by
                rw [Real.log_mul hcΩ1.ne' (pow_pos htop_pos n).ne', Real.log_pow]
            _ ≤ Real.log |F.eta n ri iPen| :=
                Real.log_le_log (mul_pos hcΩ1 (pow_pos htop_pos n)) h1Ω
        have hl2_hi :
            Real.log |F.eta n ri iLast| ≤ Real.log cO2 + (n : ℝ) * Real.log F.topRoot := by
          calc Real.log |F.eta n ri iLast| ≤ Real.log (cO2 * F.topRoot ^ n) :=
                Real.log_le_log hpos2 h2O
            _ = Real.log cO2 + (n : ℝ) * Real.log F.topRoot := by
                rw [Real.log_mul hcO2.ne' (pow_pos htop_pos n).ne', Real.log_pow]
        have hl2_lo :
            Real.log cΩ2 + (n : ℝ) * Real.log F.topRoot ≤ Real.log |F.eta n ri iLast| := by
          calc Real.log cΩ2 + (n : ℝ) * Real.log F.topRoot
              = Real.log (cΩ2 * F.topRoot ^ n) := by
                rw [Real.log_mul hcΩ2.ne' (pow_pos htop_pos n).ne', Real.log_pow]
            _ ≤ Real.log |F.eta n ri iLast| :=
                Real.log_le_log (mul_pos hcΩ2 (pow_pos htop_pos n)) h2Ω
        have hC_ge : |Real.log cO1| + |Real.log cΩ1| + |Real.log cO2| + |Real.log cΩ2| ≤ C := by
          dsimp [C]; linarith
        dsimp only [ri] at hl1_hi hl1_lo hl2_hi hl2_lo
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (Real.log cΩ1), le_abs_self (Real.log cO2),
            abs_nonneg (Real.log cO1), abs_nonneg (Real.log cΩ2)]
        · linarith [le_abs_self (Real.log cO1), neg_abs_le (Real.log cΩ2),
            abs_nonneg (Real.log cΩ1), abs_nonneg (Real.log cO2)]
      choose crO hcrO nrO hnrO using hrow_pen_diff_O1
      let CrMax : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ crO
      have hCrMax_pos : 0 < CrMax :=
        lt_of_lt_of_le (hcrO ⟨0, by omega⟩) (Finset.le_sup' crO (Finset.mem_univ _))
      let NrMax : ℕ := Finset.univ.sup nrO
      -- Lower bound on `log|eta (d-2) (d-1)| + (1/2) * ∑_{c < d-2} log|eta (d-2) c|`
      have hpen_last_lo : ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
          c * (n : ℝ) ≤ Real.log |F.eta n iPen iLast| +
            (1 / 2 : ℝ) * ∑ c : Fin (d - 2), Real.log |F.eta n iPen ⟨c.1, by omega⟩| := by
        have hne_pl : iPen ≠ iLast := by
          intro h; have := congrArg Fin.val h; dsimp [iPen, iLast] at this; omega
        have hpair_pl : ({iPen.1, iLast.1} : Set ℕ) = {d - 2, d - 1} := rfl
        obtain ⟨_, ⟨cΩL, hcΩL, nΩL, hnΩL⟩⟩ := F.eta_offDiag_isBigTheta hne_pl
        rw [ite_eq_left hpair_pl] at hnΩL
        have hcol_lo : ∀ c : Fin (d - 2), ∃ cc > 0, ∃ nc : ℕ, ∀ n ≥ nc,
            Real.log cc + (n : ℝ) * Real.log F.topRoot ≤
              Real.log |F.eta n iPen ⟨c.1, by omega⟩| := by
          intro c
          let ci : Fin d := ⟨c.1, by omega⟩
          have hne_pc : iPen ≠ ci := by
            intro h; have := congrArg Fin.val h; dsimp [iPen, ci] at this; omega
          have hnot_pc : ({iPen.1, ci.1} : Set ℕ) ≠ {d - 2, d - 1} := by
            intro h; have hm : ci.1 ∈ ({d - 2, d - 1} : Set ℕ) := h ▸ Set.mem_insert_of_mem _ rfl
            simp [ci] at hm; omega
          obtain ⟨_, ⟨cc, hcc, nc, hnc⟩⟩ := F.eta_offDiag_isBigTheta hne_pc
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_pc] at hnc
          have hmax : max (F.γ iPen) (F.γ ci) = F.topRoot := by
            have heq : F.γ iPen = F.topRoot := F.γ_penult_eq_last
            rw [heq]
            exact max_eq_left (heq ▸ F.γ_monotone (Fin.mk_le_mk.mpr (by omega)))
          rw [hmax] at hnc
          refine ⟨cc, hcc, nc, fun n hn ↦ ?_⟩
          have h1 := hnc n hn; dsimp only at h1
          calc Real.log cc + (n : ℝ) * Real.log F.topRoot
              = Real.log (cc * F.topRoot ^ n) := by
                rw [Real.log_mul hcc.ne' (pow_pos F.topRoot_pos n).ne', Real.log_pow]
            _ ≤ Real.log |F.eta n iPen ci| :=
                Real.log_le_log (mul_pos hcc (pow_pos F.topRoot_pos n)) h1
        choose cc hcc nc hnc using hcol_lo
        let Ncol : ℕ := Finset.univ.sup nc
        let Cconst : ℝ := |Real.log cΩL| + (1 / 2 : ℝ) * ∑ c : Fin (d - 2), |Real.log (cc c)|
        let rate : ℝ := ((d - 2 : ℕ) : ℝ) / 2 * Real.log F.topRoot + Real.log |F.δLast|
        have hrate_pos : 0 < rate := by
          have hd2_ge2 : (2 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d - 2)
          have h1 : (1 : ℝ) ≤ ((d - 2 : ℕ) : ℝ) / 2 := by linarith
          dsimp [rate]
          nlinarith
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * Cconst / rate + 1)
        refine ⟨rate / 2, half_pos hrate_pos, max (max nΩL Ncol) (max N₀ 1), fun n hn ↦ ?_⟩
        have hn_L : nΩL ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
        have hn_col : Ncol ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
        have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
        have hL_ge := hnΩL n hn_L; dsimp only at hL_ge
        have hlogL :
            Real.log cΩL + (n : ℝ) * Real.log |F.δLast| ≤ Real.log |F.eta n iPen iLast| := by
          calc Real.log cΩL + (n : ℝ) * Real.log |F.δLast|
              = Real.log (cΩL * |F.δLast| ^ n) := by
                rw [Real.log_mul hcΩL.ne' (pow_pos hδ_pos n).ne', Real.log_pow]
            _ ≤ Real.log |F.eta n iPen iLast| :=
                Real.log_le_log (mul_pos hcΩL (pow_pos hδ_pos n)) hL_ge
        have hsum_ge : (∑ c : Fin (d - 2), Real.log (cc c)) +
            ((d - 2 : ℕ) : ℝ) * (n : ℝ) * Real.log F.topRoot ≤
            ∑ c : Fin (d - 2), Real.log |F.eta n iPen ⟨c.1, by omega⟩| := by
          calc (∑ c : Fin (d - 2), Real.log (cc c)) +
                ((d - 2 : ℕ) : ℝ) * (n : ℝ) * Real.log F.topRoot
              = ∑ c : Fin (d - 2), (Real.log (cc c) + (n : ℝ) * Real.log F.topRoot) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                ring
            _ ≤ ∑ c : Fin (d - 2), Real.log |F.eta n iPen ⟨c.1, by omega⟩| :=
                Finset.sum_le_sum fun c _ ↦
                  hnc c n ((Finset.le_sup (Finset.mem_univ c)).trans hn_col)
        have hC_ge1 :
            -Cconst ≤ Real.log cΩL + (1 / 2 : ℝ) * ∑ c : Fin (d - 2), Real.log (cc c) := by
          have h1 : -|Real.log cΩL| ≤ Real.log cΩL := neg_abs_le _
          have h2 :
              -(∑ c : Fin (d - 2), |Real.log (cc c)|) ≤ ∑ c : Fin (d - 2), Real.log (cc c) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_le_sum fun c _ ↦ neg_abs_le _
          dsimp [Cconst]; linarith
        have hN₀_real : 2 * Cconst / rate < (n : ℝ) := by
          have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_N₀
          linarith
        have hmul : 2 * Cconst < (n : ℝ) * rate := by
          have h1 := (div_lt_iff₀ hrate_pos).mp hN₀_real
          linarith [mul_comm (n : ℝ) rate]
        calc (rate / 2) * (n : ℝ)
            = (n : ℝ) * rate - (n : ℝ) * rate / 2 := by ring
          _ ≤ (n : ℝ) * rate - Cconst := by linarith
          _ ≤ (Real.log cΩL + (1 / 2 : ℝ) * ∑ c : Fin (d - 2), Real.log (cc c)) +
                (n : ℝ) * rate := by linarith
          _ ≤ Real.log |F.eta n iPen iLast| +
                (1 / 2 : ℝ) * ∑ c : Fin (d - 2), Real.log |F.eta n iPen ⟨c.1, by omega⟩| := by
              dsimp [rate]; linarith
      obtain ⟨cDiag, hcDiag, nDiag, hnDiag⟩ := hpen_last_lo
      have hdm : d - 1 = d2 + 1 := by dsimp [d2]; omega
      let cLastCol : Fin (d - 1) := ⟨d - 2, by omega⟩
      let cLast'' : Fin (d2 + 1) := finCongr hdm cLastCol
      have hcLast_eq : cLast'' = Fin.last d2 := by ext; simp [cLast'', cLastCol, d2]
      -- Uniform `O(n^{d-2})` upper bound on all `(r, d-2)`-cofactor minors of `B_{d-1}`
      have hminor_O : ∀ r : Fin (d2 + 1),
          IsBigOSeq (fun n ↦ (((F.etaLogSubmatrix n (d - 1) (by omega)).reindex
            (finCongr hdm) (finCongr hdm)).submatrix r.succAbove cLast''.succAbove).det)
            (fun n ↦ (n : ℝ) ^ (d - 2)) := by
        intro r
        change IsBigOSeq (fun n ↦ (((F.etaLogSubmatrix n (d - 1) (by omega)).reindex
            (finCongr hdm) (finCongr hdm)).submatrix r.succAbove cLast''.succAbove).det)
            (fun n ↦ (n : ℝ) ^ d2)
        exact abs_det_isBigO_pow
          (fun n ↦ ((F.etaLogSubmatrix n (d - 1) (by omega)).reindex
            (finCongr hdm) (finCongr hdm)).submatrix r.succAbove cLast''.succAbove)
          (fun n ↦ (n : ℝ)) (fun n ↦ Nat.cast_nonneg n)
          fun a b ↦ F.log_abs_eta_isBigO
            ⟨((finCongr hdm).symm (r.succAbove a)).1, by omega⟩
            ⟨((finCongr hdm).symm (cLast''.succAbove b)).1, by omega⟩
      choose cMinO hcMinO nMinO hnMinO using hminor_O
      let CminMax : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ cMinO
      let NminMax : ℕ := Finset.univ.sup nMinO
      let Ctail : ℝ := (d : ℝ) * CrMax * CminMax
      obtain ⟨Ntail, hNtail⟩ := exists_nat_gt (2 * Ctail / (cDiag * cSub) + 1)
      refine ⟨(cDiag * cSub) / 2, by positivity,
        max (max F.rootThreshold (max nSub nDiag)) (max (max NrMax NminMax) (max Ntail 1)),
        fun n hn ↦ ?_⟩
      dsimp only
      have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
      have hn_Sub : nSub ≤ n := le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_of_max_le_left hn))
      have hn_Diag : nDiag ≤ n := le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_of_max_le_left hn))
      have hn_Nr : NrMax ≤ n := le_trans (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_of_max_le_right hn))
      have hn_Nmin : NminMax ≤ n := le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_of_max_le_right hn))
      have hn_Ntail : Ntail ≤ n := le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_of_max_le_right hn))
      have hn_1 : 1 ≤ n := le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_of_max_le_right hn))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
      let B : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ := F.etaLogSubmatrix n (d - 1) (by omega)
      -- Add `∑_{c ∈ Finset.univ.erase cLastCol} (1/2) * col c` to `col cLastCol`
      let addVec : Fin (d - 1) → ℝ := fun r ↦
        ∑ c ∈ Finset.univ.erase cLastCol, (1 / 2 : ℝ) * B r c
      let B' : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
        B.updateCol cLastCol (fun r ↦ B r cLastCol + addVec r)
      have hdet_eq : B'.det = B.det := by
        dsimp [B']
        have hsum_fn : (fun r ↦ B r cLastCol + addVec r) = B.col cLastCol + addVec := by
          ext r; rfl
        rw [hsum_fn, Matrix.det_updateCol_add]
        have hself : B.updateCol cLastCol (B.col cLastCol) = B := by
          ext i j
          by_cases hj : j = cLastCol <;> simp [hj]
        rw [hself]
        suffices hzero : (B.updateCol cLastCol addVec).det = 0 by linarith
        have hsum_det : (B.updateCol cLastCol addVec).det =
            ∑ c ∈ Finset.univ.erase cLastCol,
              (B.updateCol cLastCol (fun r ↦ (1 / 2 : ℝ) * B r c)).det := by
          have hfin : ∀ s : Finset (Fin (d - 1)), s ⊆ Finset.univ.erase cLastCol →
              (B.updateCol cLastCol (fun r ↦ ∑ c ∈ s, (1 / 2 : ℝ) * B r c)).det =
                ∑ c ∈ s, (B.updateCol cLastCol (fun r ↦ (1 / 2 : ℝ) * B r c)).det := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              intro _
              simp only [Finset.sum_empty]
              have hzero0 : (fun _ : Fin (d - 1) ↦ (0 : ℝ)) = (0 : ℝ) • B.col cLastCol := by
                ext r; simp
              rw [hzero0, Matrix.det_updateCol_smul, zero_mul]
            | @insert a s ha ih =>
              intro hs
              have hfun : (fun r ↦ ∑ c ∈ insert a s, (1 / 2 : ℝ) * B r c) =
                  (fun r ↦ (1 / 2 : ℝ) * B r a) +
                  (fun r ↦ ∑ c ∈ s, (1 / 2 : ℝ) * B r c) := by
                ext r; simp [Finset.sum_insert ha]
              rw [hfun, Matrix.det_updateCol_add, Finset.sum_insert ha,
                ih (Finset.Subset.trans (Finset.subset_insert a s) hs)]
          exact hfin _ (Finset.Subset.refl _)
        rw [hsum_det]
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hne_c : c ≠ cLastCol := (Finset.mem_erase.mp hc).1
        have hcol_smul : (fun r ↦ (1 / 2 : ℝ) * B r c) = (1 / 2 : ℝ) • B.col c := by
          ext r; simp [smul_eq_mul]
        rw [hcol_smul, Matrix.det_updateCol_smul]
        have hdup : (B.updateCol cLastCol (B.col c)).det = 0 :=
          Matrix.det_zero_of_column_eq hne_c.symm (fun r ↦ by simp [Matrix.updateCol_apply])
        rw [hdup, mul_zero]
      -- Expand `det B'` along column `cLastCol`: reindex `Fin (d - 1)` as `Fin (d2 + 1)`
      let B'' : Matrix (Fin (d2 + 1)) (Fin (d2 + 1)) ℝ :=
        B'.reindex (finCongr hdm) (finCongr hdm)
      have hdet_reidx : B''.det = B'.det := Matrix.det_reindex_self (finCongr hdm) B'
      have hexp := Matrix.det_succ_column B'' cLast''
      -- Separate row `r = cLast''` from `r ≠ cLast''`
      have hrow_split : B''.det =
          (-1 : ℝ) ^ (cLast''.1 + cLast''.1) * B'' cLast'' cLast'' *
            (B''.submatrix cLast''.succAbove cLast''.succAbove).det +
          ∑ r ∈ Finset.univ.erase cLast'',
            (-1 : ℝ) ^ (r.1 + cLast''.1) * B'' r cLast'' *
              (B''.submatrix r.succAbove cLast''.succAbove).det := by
        rw [hexp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ cLast'')]
      -- The `(cLast'', cLast'')` minor is `B_{d-2}`
      have hmain_minor : |(B''.submatrix cLast''.succAbove cLast''.succAbove).det| =
          |(F.etaLogSubmatrix n d2 (by omega)).det| := by
        congr 2
        ext a b
        simp only [Matrix.submatrix_apply, B'', B', Matrix.reindex_apply]
        have ha_val : ((finCongr hdm).symm (cLast''.succAbove a)).1 = a.1 := by
          rw [hcLast_eq]
          dsimp [Fin.succAbove]
          split_ifs with h
          · rfl
          · have : (a.castSucc : Fin (d2 + 1)) < Fin.last d2 := Fin.castSucc_lt_last a
            exact absurd this h
        have hb_val : ((finCongr hdm).symm (cLast''.succAbove b)).1 = b.1 := by
          rw [hcLast_eq]
          dsimp [Fin.succAbove]
          split_ifs with h
          · rfl
          · have : (b.castSucc : Fin (d2 + 1)) < Fin.last d2 := Fin.castSucc_lt_last b
            exact absurd this h
        have hb_ne : ((finCongr hdm).symm (cLast''.succAbove b)) ≠ cLastCol := by
          intro h
          have hv := congrArg Fin.val h
          rw [hb_val] at hv
          have hb_lt := b.2
          dsimp [cLastCol, d2] at hv hb_lt
          omega
        rw [Matrix.updateCol_ne hb_ne]
        change Real.log |F.eta n ⟨((finCongr hdm).symm (cLast''.succAbove a)).1, by omega⟩
            ⟨((finCongr hdm).symm (cLast''.succAbove b)).1, by omega⟩| =
          Real.log |F.eta n ⟨a.1, by omega⟩ ⟨b.1, by omega⟩|
        simp only [ha_val, hb_val]
      -- Bound `(cLast'', cLast'')` entry
      have hdiag_entry_le : cDiag * (n : ℝ) ≤ |B'' cLast'' cLast''| := by
        have hdiag_val : B'' cLast'' cLast'' =
            -(Real.log |F.eta n iPen iLast| +
              (1 / 2 : ℝ) * ∑ c : Fin d2, Real.log |F.eta n iPen ⟨c.1, by omega⟩|) := by
          have hc_eq : B'' cLast'' cLast'' = B' cLastCol cLastCol := by
            change B' ((finCongr hdm).symm cLast'') ((finCongr hdm).symm cLast'') =
              B' cLastCol cLastCol
            rw [show (finCongr hdm).symm cLast'' = cLastCol from
              (finCongr hdm).symm_apply_apply cLastCol]
          rw [hc_eq]
          dsimp only [B']
          rw [Matrix.updateCol_self]
          have hsum_0 : ∑ c : Fin d, Real.log |F.eta n iPen c| = 0 :=
            F.sum_log_abs_eta_eq_zero hn_rt iPen
          have hsum_split : (∑ c : Fin d, Real.log |F.eta n iPen c|) =
              Real.log |F.eta n iPen iLast| + Real.log |F.eta n iPen iPen| +
                ∑ c : Fin d2, Real.log |F.eta n iPen ⟨c.1, by omega⟩| := by
            have hd_s : (d2 + 1) + 1 = d := by dsimp [d2]; omega
            have heq_all := Fintype.sum_equiv (finCongr hd_s)
              (fun c : Fin ((d2 + 1) + 1) ↦ Real.log |F.eta n iPen ⟨c.1, by omega⟩|)
              (fun c : Fin d ↦ Real.log |F.eta n iPen c|)
              (fun c ↦ rfl)
            rw [← heq_all, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
            have heq1 : Real.log |F.eta n iPen ⟨(Fin.last d2 : Fin (d2 + 1)).castSucc.1,
                by omega⟩| = Real.log |F.eta n iPen iPen| := rfl
            have heq2 : Real.log |F.eta n iPen ⟨(Fin.last (d2 + 1)).1, by omega⟩| =
                Real.log |F.eta n iPen iLast| := by
              congr 3; ext; dsimp [iLast, d2]; omega
            change (∑ c : Fin d2, Real.log |F.eta n iPen ⟨c.1, by omega⟩|) +
                Real.log |F.eta n iPen ⟨(Fin.last d2 : Fin (d2 + 1)).castSucc.1, by omega⟩| +
                Real.log |F.eta n iPen ⟨(Fin.last (d2 + 1)).1, by omega⟩| = _
            rw [heq1, heq2]
            ring
          have hadd_eq : addVec cLastCol =
              (1 / 2 : ℝ) * ∑ c : Fin d2, Real.log |F.eta n iPen ⟨c.1, by omega⟩| := by
            dsimp [addVec]
            rw [← Finset.mul_sum]
            congr 1
            let e : Fin d2 ≃ Finset.univ.erase cLastCol :=
              { toFun := fun c ↦ ⟨⟨c.1, by dsimp [d2] at c ⊢; omega⟩,
                  Finset.mem_erase.mpr
                    ⟨by intro h; have := congrArg Fin.val h; dsimp [cLastCol] at this; omega,
                     Finset.mem_univ _⟩⟩
                invFun := fun c ↦ ⟨c.1.1, by
                  have hne : c.1 ≠ cLastCol := (Finset.mem_erase.mp c.2).1
                  have hv : c.1.1 ≠ d - 2 := Fin.val_ne_of_ne hne
                  have hlt := c.1.2
                  dsimp [d2]; omega⟩
                left_inv := fun c ↦ by ext; rfl
                right_inv := fun c ↦ by ext; rfl }
            rw [← Finset.sum_coe_sort (Finset.univ.erase cLastCol)]
            refine (Fintype.sum_equiv e
              (fun c : Fin d2 ↦ Real.log |F.eta n iPen ⟨c.1, by omega⟩|)
              (fun c : Finset.univ.erase cLastCol ↦ B cLastCol c.1)
              (fun c ↦ rfl)).symm
          have hB_diag : B cLastCol cLastCol = Real.log |F.eta n iPen iPen| := rfl
          linarith
        rw [hdiag_val, abs_neg]
        have h1 := hnDiag n hn_Diag
        exact (le_trans h1 (le_abs_self _))
      have hmain_ge : cDiag * cSub * (n : ℝ) ^ (d - 1) ≤
          |(-1 : ℝ) ^ (cLast''.1 + cLast''.1) * B'' cLast'' cLast'' *
            (B''.submatrix cLast''.succAbove cLast''.succAbove).det| := by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hmain_minor]
        have hsub := hnSub n hn_Sub; dsimp only [d2] at hsub ⊢
        have hpow_split : (n : ℝ) ^ (d - 1) = (n : ℝ) * (n : ℝ) ^ (d - 2) := by
          rw [show d - 1 = 1 + (d - 2) by omega, pow_add, pow_one]
        rw [hpow_split]
        calc cDiag * cSub * ((n : ℝ) * (n : ℝ) ^ (d - 2))
            = (cDiag * (n : ℝ)) * (cSub * (n : ℝ) ^ (d - 2)) := by ring
          _ ≤ |B'' cLast'' cLast''| * |(F.etaLogSubmatrix n (d - 2) (by omega)).det| :=
              mul_le_mul hdiag_entry_le hsub (by positivity) (abs_nonneg _)
      -- Bound every `(r, cLast'')` off-row cofactor term for `r ≠ cLast''`
      have htail_le : |∑ r ∈ Finset.univ.erase cLast'',
          (-1 : ℝ) ^ (r.1 + cLast''.1) * B'' r cLast'' *
            (B''.submatrix r.succAbove cLast''.succAbove).det| ≤ Ctail * (n : ℝ) ^ (d - 2) := by
        have hterm : ∀ r ∈ Finset.univ.erase cLast'',
            |(-1 : ℝ) ^ (r.1 + cLast''.1) * B'' r cLast'' *
              (B''.submatrix r.succAbove cLast''.succAbove).det| ≤
              CrMax * CminMax * (n : ℝ) ^ (d - 2) := by
          intro r hr
          have hr_ne : (finCongr hdm).symm r ≠ cLastCol := by
            intro h; exact (Finset.mem_erase.mp hr).1 ((finCongr hdm).symm_apply_eq.mp h)
          have hr_lt : ((finCongr hdm).symm r).1 < d - 2 := by
            have hne := Fin.val_ne_of_ne hr_ne
            have hlt := ((finCongr hdm).symm r).2
            change ((finCongr hdm).symm r).1 ≠ d - 2 at hne
            omega
          let r2 : Fin (d - 2) := ⟨((finCongr hdm).symm r).1, hr_lt⟩
          have hcol_bound : |B'' r cLast''| ≤ CrMax := by
            have hval : B'' r cLast'' =
                (1 / 2 : ℝ) * (Real.log |F.eta n ⟨r2.1, by omega⟩ iPen| -
                  Real.log |F.eta n ⟨r2.1, by omega⟩ iLast|) := by
              have hrc_eq : B'' r cLast'' = B' ((finCongr hdm).symm r) cLastCol := by
                change B' ((finCongr hdm).symm r) ((finCongr hdm).symm cLast'') =
                  B' ((finCongr hdm).symm r) cLastCol
                rw [show (finCongr hdm).symm cLast'' = cLastCol from
                  (finCongr hdm).symm_apply_apply cLastCol]
              rw [hrc_eq]
              dsimp only [B']
              rw [Matrix.updateCol_self]
              let rCol : Fin (d - 1) := (finCongr hdm).symm r
              let ri : Fin d := ⟨rCol.1, by omega⟩
              have hsum0 := F.sum_log_abs_eta_eq_zero hn_rt ri
              have hsum_split : (∑ c : Fin d, Real.log |F.eta n ri c|) =
                  (∑ c ∈ Finset.univ.erase cLastCol, B rCol c) +
                    B rCol cLastCol + Real.log |F.eta n ri iLast| := by
                have hd_s : (d - 1) + 1 = d := by omega
                have heq_all := Fintype.sum_equiv (finCongr hd_s)
                  (fun c : Fin ((d - 1) + 1) ↦ Real.log |F.eta n ri ⟨c.1, by omega⟩|)
                  (fun c : Fin d ↦ Real.log |F.eta n ri c|)
                  (fun c ↦ rfl)
                rw [← heq_all, Fin.sum_univ_castSucc]
                have hcast : (∑ c : Fin (d - 1), B rCol c) =
                    (∑ c ∈ Finset.univ.erase cLastCol, B rCol c) + B rCol cLastCol := by
                  rw [← Finset.add_sum_erase Finset.univ (fun c : Fin (d - 1) ↦ B rCol c)
                    (Finset.mem_univ cLastCol), add_comm]
                have hlast_eq : Real.log |F.eta n ri ⟨(Fin.last (d - 1)).1, by omega⟩| =
                    Real.log |F.eta n ri iLast| := rfl
                change (∑ c : Fin (d - 1), B rCol c) +
                    Real.log |F.eta n ri ⟨(Fin.last (d - 1)).1, by omega⟩| = _
                rw [hcast, hlast_eq]
              have hB_pen : B rCol cLastCol = Real.log |F.eta n ri iPen| := rfl
              have hadd_eq : addVec rCol =
                  (1 / 2 : ℝ) * ∑ c ∈ Finset.univ.erase cLastCol, B rCol c := by
                dsimp [addVec]; rw [Finset.mul_sum]
              have hsum_erase : (∑ c ∈ Finset.univ.erase cLastCol, B rCol c) =
                  -Real.log |F.eta n ri iPen| - Real.log |F.eta n ri iLast| := by
                linarith
              change B rCol cLastCol + addVec rCol = _
              rw [hB_pen, hadd_eq, hsum_erase]
              ring
            rw [hval, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            have h1 := hnrO r2 n ((Finset.le_sup (Finset.mem_univ r2)).trans hn_Nr)
            have h2 := Finset.le_sup' crO (Finset.mem_univ r2)
            linarith
          have hminor_bound : |(B''.submatrix r.succAbove cLast''.succAbove).det| ≤
              CminMax * (n : ℝ) ^ (d - 2) := by
            have hsub_eq : B''.submatrix r.succAbove cLast''.succAbove =
                ((F.etaLogSubmatrix n (d - 1) (by omega)).reindex
                  (finCongr hdm) (finCongr hdm)).submatrix r.succAbove cLast''.succAbove := by
              ext a b
              simp only [Matrix.submatrix_apply, B'', B', Matrix.reindex_apply]
              have hb_ne : ((finCongr hdm).symm (cLast''.succAbove b)) ≠ cLastCol := by
                intro h
                have := congrArg (finCongr hdm) h
                rw [(finCongr hdm).apply_symm_apply] at this
                exact Fin.succAbove_ne cLast'' b this
              rw [Matrix.updateCol_ne hb_ne]
            rw [hsub_eq]
            have h1 := hnMinO r n ((Finset.le_sup (Finset.mem_univ r)).trans hn_Nmin)
            have h2 := Finset.le_sup' cMinO (Finset.mem_univ r)
            have hpow_nn : 0 ≤ (n : ℝ) ^ (d - 2) := pow_nonneg (Nat.cast_nonneg n) _
            exact h1.trans (mul_le_mul_of_nonneg_right h2 hpow_nn)
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact (mul_le_mul hcol_bound hminor_bound (abs_nonneg _) hCrMax_pos.le).trans_eq
            (mul_assoc _ _ _).symm
        have hCmin_nn : 0 ≤ CminMax :=
          le_trans (hcMinO ⟨0, by omega⟩).le (Finset.le_sup' cMinO (Finset.mem_univ _))
        calc |∑ r ∈ Finset.univ.erase cLast'',
              (-1 : ℝ) ^ (r.1 + cLast''.1) * B'' r cLast'' *
                (B''.submatrix r.succAbove cLast''.succAbove).det|
            ≤ ∑ r ∈ Finset.univ.erase cLast'',
                |(-1 : ℝ) ^ (r.1 + cLast''.1) * B'' r cLast'' *
                  (B''.submatrix r.succAbove cLast''.succAbove).det| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r ∈ Finset.univ.erase cLast'', (CrMax * CminMax * (n : ℝ) ^ (d - 2)) :=
              Finset.sum_le_sum hterm
          _ ≤ (d : ℝ) * (CrMax * CminMax * (n : ℝ) ^ (d - 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hcard :
                  ((Finset.univ.erase cLast'' : Finset (Fin (d2 + 1))).card : ℝ) ≤ (d : ℝ) := by
                exact_mod_cast (Finset.card_le_univ _).trans (by simp [d2]; omega)
              exact mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = Ctail * (n : ℝ) ^ (d - 2) := by dsimp [Ctail]; ring
      have hNtail_real : 2 * Ctail / (cDiag * cSub) < (n : ℝ) := by
        have : (Ntail : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_Ntail
        linarith
      have htail_lt : Ctail * (n : ℝ) ^ (d - 2) < ((cDiag * cSub) / 2) * (n : ℝ) ^ (d - 1) := by
        have h1 : 2 * Ctail < (cDiag * cSub) * (n : ℝ) := by
          have := (div_lt_iff₀ (mul_pos hcDiag hcSub)).mp hNtail_real
          linarith
        have hpow_pos : 0 < (n : ℝ) ^ (d - 2) := pow_pos hn_pos _
        have hpow_split : (n : ℝ) ^ (d - 1) = (n : ℝ) * (n : ℝ) ^ (d - 2) := by
          rw [show d - 1 = 1 + (d - 2) by omega, pow_add, pow_one]
        rw [hpow_split]
        calc Ctail * (n : ℝ) ^ (d - 2)
            < ((cDiag * cSub) * (n : ℝ) / 2) * (n : ℝ) ^ (d - 2) :=
              mul_lt_mul_of_pos_right (by linarith) hpow_pos
          _ = ((cDiag * cSub) / 2) * ((n : ℝ) * (n : ℝ) ^ (d - 2)) := by ring
      have htri : |(-1 : ℝ) ^ (cLast''.1 + cLast''.1) * B'' cLast'' cLast'' *
            (B''.submatrix cLast''.succAbove cLast''.succAbove).det| -
          |∑ r ∈ Finset.univ.erase cLast'',
            (-1 : ℝ) ^ (r.1 + cLast''.1) * B'' r cLast'' *
              (B''.submatrix r.succAbove cLast''.succAbove).det| ≤ |B''.det| := by
        let tLead := (-1 : ℝ) ^ (cLast''.1 + cLast''.1) * B'' cLast'' cLast'' *
          (B''.submatrix cLast''.succAbove cLast''.succAbove).det
        let tTail := ∑ r ∈ Finset.univ.erase cLast'',
          (-1 : ℝ) ^ (r.1 + cLast''.1) * B'' r cLast'' *
            (B''.submatrix r.succAbove cLast''.succAbove).det
        calc |tLead| - |tTail|
            = |tLead| - |-tTail| := by rw [abs_neg]
          _ ≤ |tLead - (-tTail)| := abs_sub_abs_le_abs_sub tLead (-tTail)
          _ = |tLead + tTail| := by rw [sub_neg_eq_add]
          _ = |B''.det| := by rw [hrow_split]
      rw [← hdet_eq, ← hdet_reidx]
      linarith

end SplitRecurrenceFamily

end Papers.arxiv_2406_01111
