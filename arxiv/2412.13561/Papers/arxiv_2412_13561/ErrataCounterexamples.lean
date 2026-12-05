module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan John Gerrard, Kohei Motegi, Kazumitsu
   Sakai, "Higher rank elliptic partition functions and multisymmetric elliptic functions",
   arXiv:2412.13561 (v1), https://arxiv.org/abs/2412.13561, DOI:
   https://doi.org/10.1016/j.nuclphysb.2025.116805. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13561.RationalWeight
public import Papers.arxiv_2412_13561.TrigonometricWeight
public import Papers.arxiv_2412_13561.EllipticWeight
import all Papers.arxiv_2412_13561.TrainSymmetry
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Field
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Non-Vacuity Witnesses for Source Discrepancies

Formalizes genuine-carrier counterexamples and repaired non-vacuity witnesses for the four
verified source discrepancies in Gerrard--Motegi--Sakai (`arXiv:2412.13561v1`), under standard
Lean axioms:

1. **Double-subtracted offset on $\widetilde{\boldsymbol{I}}^{(p)}$** (`paperLiteralWRat`,
   `paperLiteralWTrig`, `erratum1_doubleOffset_counterexample_rat`,
   `erratum1_doubleOffset_counterexample_trig`): Definitions 2.2, 2.8, and 3.3 subtract
   $L_1^{\mathrm{I}} + \cdots + L_{p-1}^{\mathrm{I}}$ from the already-local index
   $\widetilde{I}_a^{(p)}$. Counterexample at $\mathfrak{gl}_4$ ($M = 3$, $L_1^{\mathrm{I}} = 1$).
2. **Theta quasi-periodicity sign and Felder--Schorr character exponent**
   (`erratum2_theta_add_tau_missing_neg`, `erratum2_prop3_1_missing_two_pi_i`): eq. (22)
   (\eqref{theta-quasiperiodicity}) omits the leading minus sign in
   $[z + \tau] = -e^{-2\pi i z - \pi i \tau}[z]$, and Proposition 3.1 writes $e^\alpha$ instead of
   $e^{2\pi i \alpha}$.
3. **Middle RHS dynamical shift in the dYBE** (`EllipticDynamicalRMatrix.embed13Shifted`,
   `erratum3_dybe_rhs_middle_shift_counterexample`, `dybe_valid_at_counterexample_point`):
   eq. (25) (\eqref{dYBE}) shifts $\lambda \mapsto \lambda - \gamma h_2$ in the middle factor on
   both sides.
4. **Missing $+ 1$ on $L_{M-1}^{\mathrm{II}}$ in Case A** (`erratum4_caseA_missing_succ_LII`,
   `erratum4_caseA_valid_at_counterexample_point`): Proposition 3.2(3) leaves
   $L_{M-1}^{\mathrm{II}}$ unincremented on the RHS despite inserting $z_{k_M}^{(M)}$ into
   $\boldsymbol{w}_{\mathrm{II}}^{(M-1)}$.
-/

public section

namespace Papers.arxiv_2412_13561

open Complex Filter Topology
open scoped BigOperators Matrix Real
open EllipticDynamicalRMatrix

/-! ### Shared period-lattice non-membership helpers for `τ = I` -/

section LatticeHelpers

private theorem notMem_periodLattice_I_of_im {z : ℂ} (h : ∀ n : ℤ, z.im ≠ (n : ℝ)) :
    z ∉ EllipticGamma.periodLattice Complex.I := by
  intro hmem
  obtain ⟨m, n, hmn⟩ := EllipticGamma.mem_periodLattice_iff.mp hmem
  exact h n (by simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hmn)

private theorem notMem_periodLattice_I_of_re {z : ℂ} (h : ∀ m : ℤ, z.re ≠ (m : ℝ)) :
    z ∉ EllipticGamma.periodLattice Complex.I := by
  intro hmem
  obtain ⟨m, n, hmn⟩ := EllipticGamma.mem_periodLattice_iff.mp hmem
  exact h m (by simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re hmn)

private theorem notMem_I_of_im_eq {z : ℂ} {k c : ℤ} (hz : (k : ℝ) * z.im = (c : ℝ))
    (hnd : ¬ k ∣ c) : z ∉ EllipticGamma.periodLattice Complex.I :=
  notMem_periodLattice_I_of_im fun n him ↦ hnd ⟨n, by rw [him] at hz; exact_mod_cast hz.symm⟩

private theorem notMem_I_of_re_eq {z : ℂ} {k c : ℤ} (hz : (k : ℝ) * z.re = (c : ℝ))
    (hnd : ¬ k ∣ c) : z ∉ EllipticGamma.periodLattice Complex.I :=
  notMem_periodLattice_I_of_re fun m hre ↦ hnd ⟨m, by rw [hre] at hz; exact_mod_cast hz.symm⟩

end LatticeHelpers

/-! ### 1. Erratum 1: Double-subtracted `leftOffset` on `elemTildeI` -/

section Erratum1

/-- Literal formula of Definition 2.2 (eq. (8), \eqref{4-extended-wavefunction}) in
`IKhigherrank-arxiv.tex`, subtracting `leftOffset L_I q.castSucc` from the already-squeezed
lower-layer indices `elemTildeI`. -/
noncomputable def paperLiteralWRat {K : Type*} [Field K] {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L_top : ℕ) (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ) : K :=
  ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)),
    (∏ q : Fin m, (∏ a : Fin (k q.castSucc),
      (∏ i ∈ Finset.univ.filter (fun i : Fin (L_I q + k q.succ + L_II q) ↦
          i.1 + 1 < elemTildeI L_I L_II L_top I q a - leftOffset L_I q.castSucc),
        (x q.castSucc (σ q.castSucc a) -
          mergedVarFin (y_I q) (x q.succ ∘ σ q.succ) (y_II q) i)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin (L_I q + k q.succ + L_II q) ↦
          elemTildeI L_I L_II L_top I q a - leftOffset L_I q.castSucc < i.1 + 1),
        (x q.castSucc (σ q.castSucc a) -
          mergedVarFin (y_I q) (x q.succ ∘ σ q.succ) (y_II q) i + 1))) *
      (∏ a : Fin (k q.castSucc), ∏ b : Fin (k q.castSucc), if a < b then
        (x q.castSucc (σ q.castSucc a) - x q.castSucc (σ q.castSucc b) - 1) /
          (x q.castSucc (σ q.castSucc a) - x q.castSucc (σ q.castSucc b)) else 1)) *
    ((∏ a : Fin (k (Fin.last m)),
      (∏ i ∈ Finset.univ.filter (fun i : Fin L_top ↦
          i.1 + 1 < elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)),
        (x (Fin.last m) (σ (Fin.last m) a) - y_top i)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin L_top ↦
          elemI I (Fin.last m) a - leftOffset L_I (Fin.last m) < i.1 + 1),
        (x (Fin.last m) (σ (Fin.last m) a) - y_top i + 1))) *
      (∏ a : Fin (k (Fin.last m)), ∏ b : Fin (k (Fin.last m)), if a < b then
        (x (Fin.last m) (σ (Fin.last m) a) - x (Fin.last m) (σ (Fin.last m) b) - 1) /
          (x (Fin.last m) (σ (Fin.last m) a) - x (Fin.last m) (σ (Fin.last m) b)) else 1))

theorem paperLiteralWRat_def {K : Type*} [Field K] {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L_top : ℕ) (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ) :
    paperLiteralWRat k L_I L_II L_top x y_I y_II y_top I =
      ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)),
        (∏ q : Fin m, (∏ a : Fin (k q.castSucc),
          (∏ i ∈ Finset.univ.filter (fun i : Fin (L_I q + k q.succ + L_II q) ↦
              i.1 + 1 < elemTildeI L_I L_II L_top I q a - leftOffset L_I q.castSucc),
            (x q.castSucc (σ q.castSucc a) -
              mergedVarFin (y_I q) (x q.succ ∘ σ q.succ) (y_II q) i)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (L_I q + k q.succ + L_II q) ↦
              elemTildeI L_I L_II L_top I q a - leftOffset L_I q.castSucc < i.1 + 1),
            (x q.castSucc (σ q.castSucc a) -
              mergedVarFin (y_I q) (x q.succ ∘ σ q.succ) (y_II q) i + 1))) *
          (∏ a : Fin (k q.castSucc), ∏ b : Fin (k q.castSucc), if a < b then
            (x q.castSucc (σ q.castSucc a) - x q.castSucc (σ q.castSucc b) - 1) /
              (x q.castSucc (σ q.castSucc a) - x q.castSucc (σ q.castSucc b)) else 1)) *
        ((∏ a : Fin (k (Fin.last m)),
          (∏ i ∈ Finset.univ.filter (fun i : Fin L_top ↦
              i.1 + 1 < elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)),
            (x (Fin.last m) (σ (Fin.last m) a) - y_top i)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin L_top ↦
              elemI I (Fin.last m) a - leftOffset L_I (Fin.last m) < i.1 + 1),
            (x (Fin.last m) (σ (Fin.last m) a) - y_top i + 1))) *
          (∏ a : Fin (k (Fin.last m)), ∏ b : Fin (k (Fin.last m)), if a < b then
            (x (Fin.last m) (σ (Fin.last m) a) - x (Fin.last m) (σ (Fin.last m) b) - 1) /
              (x (Fin.last m) (σ (Fin.last m) a) - x (Fin.last m) (σ (Fin.last m) b)) else 1)) :=
  by rfl

/-- Literal formula of Definition 2.8 (eq. (19), \eqref{6-extended-wavefunction}) in
`IKhigherrank-arxiv.tex`, subtracting `leftOffset L_I r.castSucc` from the already-squeezed
lower-layer indices `elemTildeI`. -/
noncomputable def paperLiteralWTrig {K : Type*} [Field K] {m : ℕ} (q : K) (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L_top : ℕ) (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ) : K :=
  ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)),
    (∏ r : Fin m,
      trigLayerWeight q (u r.castSucc ∘ σ r.castSucc)
        (mergedVarFin (v_I r) (u r.succ ∘ σ r.succ) (v_II r))
        (fun a ↦ elemTildeI L_I L_II L_top I r a - leftOffset L_I r.castSucc)) *
    trigLayerWeight q (u (Fin.last m) ∘ σ (Fin.last m)) v_top
      (fun a ↦ elemI I (Fin.last m) a - leftOffset L_I (Fin.last m))

theorem paperLiteralWTrig_def {K : Type*} [Field K] {m : ℕ} (q : K) (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L_top : ℕ) (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ) :
    paperLiteralWTrig q k L_I L_II L_top u v_I v_II v_top I =
      ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)),
        (∏ r : Fin m,
          trigLayerWeight q (u r.castSucc ∘ σ r.castSucc)
            (mergedVarFin (v_I r) (u r.succ ∘ σ r.succ) (v_II r))
            (fun a ↦ elemTildeI L_I L_II L_top I r a - leftOffset L_I r.castSucc)) *
        trigLayerWeight q (u (Fin.last m) ∘ σ (Fin.last m)) v_top
          (fun a ↦ elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)) := by rfl

private theorem subsingleton_perm_of_k_one {m : ℕ} {k : Fin (m + 1) → ℕ}
    (hk : ∀ p, k p = 1) : Subsingleton ((p : Fin (m + 1)) → Equiv.Perm (Fin (k p))) :=
  ⟨fun f g ↦ funext fun p ↦ Equiv.ext fun a ↦ Fin.ext <| by
    have h1 : (f p a).1 < 1 := hk p ▸ (f p a).2
    have h2 : (g p a).1 < 1 := hk p ▸ (g p a).2
    omega⟩

private theorem erratum1_hI :
    IsFodaManabeLabel (![1, 1, 1] : Fin 3 → ℕ) ![1, 1] ![0, 0] 1 ![{2}, {2}, {3}] := by
  rw [isFodaManabeLabel_iff]
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun q ↦ ?_⟩
  · fin_cases p <;> simp [hatI_def, leftOffset_def, rightOffset_def, totalCoords_def]
  · fin_cases p <;> decide
  · fin_cases q <;> simp [hatI_def, leftOffset_def, rightOffset_def, totalCoords_def]

private theorem erratum1_elemTildeI_0
    (a : Fin ((![1, 1, 1] : Fin 3 → ℕ) (0 : Fin 2).castSucc)) :
    elemTildeI (![1, 1] : Fin 2 → ℕ) ![0, 0] 1 ![{2}, {2}, {3}] 0 a = 2 := by
  rw [elemTildeI_eq_rankInSet erratum1_hI 0 a]
  have he : elemI (![{2}, {2}, {3}] : Fin 3 → Finset ℕ) (0 : Fin 2).castSucc a = 2 :=
    Finset.mem_singleton.mp (by simpa using elemI_mem erratum1_hI (0 : Fin 2).castSucc a)
  rw [he]
  simp only [rankInSet_def, activeCoords_def, hatI_def, leftOffset_def, rightOffset_def,
    totalCoords_def, Fin.sum_univ_two, Nat.reduceAdd, Fin.isValue, Fin.castSucc_zero,
    lt_self_iff_false, ↓reduceIte, Fin.castSucc_one, not_lt_zero, add_zero, zero_add,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, tsub_zero,
    Fin.succ_zero_eq_one, zero_lt_one, Finset.union_singleton]
  decide

private theorem erratum1_elemTildeI_1
    (a : Fin ((![1, 1, 1] : Fin 3 → ℕ) (1 : Fin 2).castSucc)) :
    elemTildeI (![1, 1] : Fin 2 → ℕ) ![0, 0] 1 ![{2}, {2}, {3}] 1 a = 1 := by
  rw [elemTildeI_eq_rankInSet erratum1_hI 1 a]
  have he : elemI (![{2}, {2}, {3}] : Fin 3 → Finset ℕ) (1 : Fin 2).castSucc a = 2 :=
    Finset.mem_singleton.mp (by simpa using elemI_mem erratum1_hI (1 : Fin 2).castSucc a)
  rw [he]
  simp only [rankInSet_def, activeCoords_def, hatI_def, leftOffset_def, rightOffset_def,
    totalCoords_def, Fin.sum_univ_two, Nat.reduceAdd, Fin.isValue, Fin.castSucc_zero,
    Fin.castSucc_one, zero_lt_one, ↓reduceIte, Matrix.cons_val_zero, lt_self_iff_false, add_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, tsub_zero, Fin.succ_one_eq_two, Fin.reduceLT,
    Finset.Icc_self, Matrix.cons_val, sdiff_sup_self, Finset.singleton_subset_iff, Finset.mem_Icc,
    Nat.reduceLeDiff, Std.le_refl, and_self, sup_of_le_left]
  decide

private theorem erratum1_elemI_last (a : Fin ((![1, 1, 1] : Fin 3 → ℕ) (Fin.last 2))) :
    elemI (![{2}, {2}, {3}] : Fin 3 → Finset ℕ) (Fin.last 2) a = 3 :=
  Finset.mem_singleton.mp (by simpa using elemI_mem erratum1_hI (Fin.last 2) a)

private theorem prod_fin_one {M : Type*} [CommMonoid M] {n : ℕ} (hn : n = 1)
    (f : Fin n → M) : (∏ i : Fin n, f i) = f ⟨0, by omega⟩ := by
  subst hn; exact Fin.prod_univ_one f

private theorem prod_filter_fin_one {M : Type*} [CommMonoid M] {n : ℕ} (hn : n = 1)
    (p : Fin n → Prop) [DecidablePred p] (f : Fin n → M) :
    (∏ i ∈ Finset.univ.filter p, f i) = if p ⟨0, by omega⟩ then f ⟨0, by omega⟩ else 1 := by
  subst hn; rw [Finset.prod_filter, Fin.prod_univ_one]; rfl

private theorem prod_filter_fin_two {M : Type*} [CommMonoid M] {n : ℕ} (hn : n = 2)
    (p : Fin n → Prop) [DecidablePred p] (f : Fin n → M) :
    (∏ i ∈ Finset.univ.filter p, f i) =
      (if p ⟨0, by omega⟩ then f ⟨0, by omega⟩ else 1) *
        (if p ⟨1, by omega⟩ then f ⟨1, by omega⟩ else 1) := by
  subst hn; rw [Finset.prod_filter, Fin.prod_univ_two]; rfl

private theorem prod_prod_fin_one_ite_lt {M : Type*} [CommMonoid M] {n : ℕ} (hn : n = 1)
    (f : Fin n → Fin n → M) :
    (∏ a : Fin n, ∏ b : Fin n, if a < b then f a b else 1) = 1 := by
  subst hn; simp

/-- Genuine $\mathfrak{gl}_4$ counterexample to the literal double-offset lower-layer bounds in
Definition 2.2 (`paperLiteralWRat`), paired with the non-vacuous repaired identity `psiRat = W_rat`
(Theorem 2.3). -/
theorem erratum1_doubleOffset_counterexample_rat :
    let k : Fin 3 → ℕ := ![1, 1, 1]
    let L_I : Fin 2 → ℕ := ![1, 1]
    let L_II : Fin 2 → ℕ := ![0, 0]
    let L_top : ℕ := 1
    let I : Fin 3 → Finset ℕ := ![{2}, {2}, {3}]
    ∃ (x : (p : Fin 3) → Fin (k p) → ℚ)
      (y_I : (q : Fin 2) → Fin (L_I q) → ℚ)
      (y_II : (q : Fin 2) → Fin (L_II q) → ℚ)
      (y_top : Fin L_top → ℚ),
      IsFodaManabeLabel k L_I L_II L_top I ∧
      (∀ p, Function.Injective (x p)) ∧
      psiRat k L_I L_II L_top x y_I y_II y_top I ≠
        paperLiteralWRat k L_I L_II L_top x y_I y_II y_top I ∧
      psiRat k L_I L_II L_top x y_I y_II y_top I =
        W_rat k L_I L_II L_top x y_I y_II y_top I := by
  let k : Fin 3 → ℕ := ![1, 1, 1]
  let L_I : Fin 2 → ℕ := ![1, 1]
  let L_II : Fin 2 → ℕ := ![0, 0]
  let L_top : ℕ := 1
  let I : Fin 3 → Finset ℕ := ![{2}, {2}, {3}]
  let x : (p : Fin 3) → Fin ((![1, 1, 1] : Fin 3 → ℕ) p) → ℚ :=
    fun p _ ↦ if p = 0 then 2 else if p = 1 then 3 else 5
  let y_I : (q : Fin 2) → Fin ((![1, 1] : Fin 2 → ℕ) q) → ℚ := fun _ _ ↦ 0
  let y_II : (q : Fin 2) → Fin ((![0, 0] : Fin 2 → ℕ) q) → ℚ :=
    fun q j ↦ False.elim (by fin_cases q <;> exact Nat.not_lt_zero _ j.2)
  let y_top : Fin 1 → ℚ := fun _ ↦ 0
  have hx : ∀ p, Function.Injective (x p) := fun p a b _ ↦ by
    have hk : (![1, 1, 1] : Fin 3 → ℕ) p = 1 := by fin_cases p <;> rfl
    exact Fin.ext (by
      have h1 : a.1 < 1 := lt_of_lt_of_eq a.2 hk
      have h2 : b.1 < 1 := lt_of_lt_of_eq b.2 hk
      omega)
  have heq := psiRat_eq_W_rat k L_I L_II L_top x y_I y_II y_top I erratum1_hI hx
  have : Subsingleton ((p : Fin 3) → Equiv.Perm (Fin (k p))) :=
    subsingleton_perm_of_k_one fun p ↦ by fin_cases p <;> rfl
  have hW : W_rat k L_I L_II L_top x y_I y_II y_top I = -2 := by
    dsimp only [k, L_I, L_II, L_top, I]
    rw [W_rat_def, Fintype.sum_subsingleton _ (fun _ ↦ 1), Fin.prod_univ_two]
    iterate 3 (rw [prod_prod_fin_one_ite_lt]; swap; rfl)
    iterate 3 (rw [prod_fin_one]; swap; rfl)
    rw [erratum1_elemTildeI_0, erratum1_elemTildeI_1, erratum1_elemI_last]
    iterate 4 (rw [prod_filter_fin_two]; swap; rfl)
    iterate 2 (rw [prod_filter_fin_one]; swap; rfl)
    simp only [Equiv.Perm.coe_one, id_eq, Function.comp_id]
    simp only [mergedVarFin_def]
    simp only [leftOffset_def, Fin.sum_univ_two, Fin.isValue, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_last,
      lt_self_iff_false, ↓reduceIte, ↓reduceDIte, Nat.zero_lt_one,
      Fin.ext_iff, x, y_I, y_top]
    norm_num
  have hlit : paperLiteralWRat k L_I L_II L_top x y_I y_II y_top I = -8 := by
    dsimp only [k, L_I, L_II, L_top, I]
    rw [paperLiteralWRat_def, Fintype.sum_subsingleton _ (fun _ ↦ 1), Fin.prod_univ_two]
    iterate 3 (rw [prod_prod_fin_one_ite_lt]; swap; rfl)
    iterate 3 (rw [prod_fin_one]; swap; rfl)
    rw [erratum1_elemTildeI_0, erratum1_elemTildeI_1, erratum1_elemI_last]
    iterate 4 (rw [prod_filter_fin_two]; swap; rfl)
    iterate 2 (rw [prod_filter_fin_one]; swap; rfl)
    simp only [Equiv.Perm.coe_one, id_eq, Function.comp_id]
    simp only [mergedVarFin_def]
    simp only [leftOffset_def, Fin.sum_univ_two, Fin.isValue, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_last,
      lt_self_iff_false, ↓reduceIte, ↓reduceDIte, Nat.zero_lt_one,
      tsub_zero, Fin.ext_iff, x, y_I, y_top]
    norm_num
  refine ⟨x, y_I, y_II, y_top, erratum1_hI, hx, ?_, heq⟩
  rw [heq, hW, hlit]; norm_num

/-- Genuine $\mathfrak{gl}_4$ counterexample to the literal double-offset lower-layer bounds in
Definition 2.8 (`paperLiteralWTrig`) at $q = 2$, paired with `psiTrig = W_trig` (Theorem 2.9). -/
theorem erratum1_doubleOffset_counterexample_trig :
    let k : Fin 3 → ℕ := ![1, 1, 1]
    let L_I : Fin 2 → ℕ := ![1, 1]
    let L_II : Fin 2 → ℕ := ![0, 0]
    let L_top : ℕ := 1
    let I : Fin 3 → Finset ℕ := ![{2}, {2}, {3}]
    let q : ℚ := 2
    ∃ (u : (p : Fin 3) → Fin (k p) → ℚ)
      (v_I : (r : Fin 2) → Fin (L_I r) → ℚ)
      (v_II : (r : Fin 2) → Fin (L_II r) → ℚ)
      (v_top : Fin L_top → ℚ),
      q ≠ 0 ∧
      IsFodaManabeLabel k L_I L_II L_top I ∧
      (∀ p, Function.Injective (u p)) ∧
      psiTrig q k L_I L_II L_top u v_I v_II v_top I ≠
        paperLiteralWTrig q k L_I L_II L_top u v_I v_II v_top I ∧
      psiTrig q k L_I L_II L_top u v_I v_II v_top I =
        W_trig q k L_I L_II L_top u v_I v_II v_top I := by
  let k : Fin 3 → ℕ := ![1, 1, 1]
  let L_I : Fin 2 → ℕ := ![1, 1]
  let L_II : Fin 2 → ℕ := ![0, 0]
  let L_top : ℕ := 1
  let I : Fin 3 → Finset ℕ := ![{2}, {2}, {3}]
  let q : ℚ := 2
  let u : (p : Fin 3) → Fin ((![1, 1, 1] : Fin 3 → ℕ) p) → ℚ :=
    fun p _ ↦ if p = 0 then 2 else if p = 1 then 3 else 5
  let v_I : (r : Fin 2) → Fin ((![1, 1] : Fin 2 → ℕ) r) → ℚ := fun _ _ ↦ 0
  let v_II : (r : Fin 2) → Fin ((![0, 0] : Fin 2 → ℕ) r) → ℚ :=
    fun r j ↦ False.elim (by fin_cases r <;> exact Nat.not_lt_zero _ j.2)
  let v_top : Fin 1 → ℚ := fun _ ↦ 0
  have hq : q ≠ 0 := by norm_num [q]
  have hu : ∀ p, Function.Injective (u p) := fun p a b _ ↦ by
    have hk : (![1, 1, 1] : Fin 3 → ℕ) p = 1 := by fin_cases p <;> rfl
    exact Fin.ext (by
      have h1 : a.1 < 1 := lt_of_lt_of_eq a.2 hk
      have h2 : b.1 < 1 := lt_of_lt_of_eq b.2 hk
      omega)
  have heq := psiTrig_eq_W_trig q hq k L_I L_II L_top u v_I v_II v_top I erratum1_hI hu
  have : Subsingleton ((p : Fin 3) → Equiv.Perm (Fin (k p))) :=
    subsingleton_perm_of_k_one fun p ↦ by fin_cases p <;> rfl
  have hW : W_trig q k L_I L_II L_top u v_I v_II v_top I = 420 := by
    dsimp only [q, k, L_I, L_II, L_top, I]
    rw [W_trig_def, Fintype.sum_subsingleton _ (fun _ ↦ 1), Fin.prod_univ_two,
      trigLayerWeight_def, trigLayerWeight_def, trigLayerWeight_def]
    iterate 3 (rw [prod_prod_fin_one_ite_lt]; swap; rfl)
    iterate 3 (rw [prod_fin_one]; swap; rfl)
    rw [erratum1_elemTildeI_0, erratum1_elemTildeI_1, erratum1_elemI_last]
    iterate 4 (rw [prod_filter_fin_two]; swap; rfl)
    iterate 2 (rw [prod_filter_fin_one]; swap; rfl)
    simp only [Equiv.Perm.coe_one, Function.comp_id]
    simp only [mergedVarFin_def]
    simp only [leftOffset_def, Fin.sum_univ_two, Fin.isValue, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_last,
      lt_self_iff_false, ↓reduceIte, ↓reduceDIte, Nat.zero_lt_one,
      Fin.ext_iff, u, v_I, v_top]
    norm_num
  have hlit : paperLiteralWTrig q k L_I L_II L_top u v_I v_II v_top I = 1260 := by
    dsimp only [q, k, L_I, L_II, L_top, I]
    rw [paperLiteralWTrig_def, Fintype.sum_subsingleton _ (fun _ ↦ 1), Fin.prod_univ_two,
      trigLayerWeight_def, trigLayerWeight_def, trigLayerWeight_def]
    iterate 3 (rw [prod_prod_fin_one_ite_lt]; swap; rfl)
    iterate 3 (rw [prod_fin_one]; swap; rfl)
    rw [erratum1_elemTildeI_0, erratum1_elemTildeI_1, erratum1_elemI_last]
    iterate 4 (rw [prod_filter_fin_two]; swap; rfl)
    iterate 2 (rw [prod_filter_fin_one]; swap; rfl)
    simp only [Equiv.Perm.coe_one, Function.comp_id]
    simp only [mergedVarFin_def]
    simp only [leftOffset_def, Fin.sum_univ_two, Fin.isValue, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_last,
      lt_self_iff_false, ↓reduceIte, ↓reduceDIte, Nat.zero_lt_one,
      tsub_zero, Fin.ext_iff, u, v_I, v_top]
    norm_num
  refine ⟨u, v_I, v_II, v_top, hq, erratum1_hI, hu, ?_, heq⟩
  rw [heq, hW, hlit]; norm_num

end Erratum1

/-! ### 2. Erratum 2: Theta quasi-periodicity sign & `e^{2πiα}` in Proposition 3.1 -/

section Erratum2

/-- Counterexample to the signless quasi-periodicity eq. (22) (\eqref{theta-quasiperiodicity})
(`[z + τ] = e^{-2πiz - πiτ}[z]`): at `τ = I, z = 1 / 2`, `[z] ≠ 0` so
`[z + τ] = -[z] e^{-2πiz - πiτ} ≠ [z] e^{-2πiz - πiτ}`. -/
theorem erratum2_theta_add_tau_missing_neg :
    ∃ τ z : ℂ, 0 < τ.im ∧
      ellipticTheta τ (z + τ) ≠
        cexp (-2 * π * Complex.I * z - π * Complex.I * τ) * ellipticTheta τ z := by
  refine ⟨Complex.I, 1 / 2, by simp, fun h ↦ ?_⟩
  rw [ellipticTheta_add_tau] at h
  have hzero : 2 * cexp (-2 * π * Complex.I * (1 / 2 : ℂ) - π * Complex.I * Complex.I) *
      ellipticTheta Complex.I (1 / 2) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp hzero with h2c | hθ
  · exact absurd h2c (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))
  · rw [ellipticTheta_def] at hθ
    exact EllipticGamma.jacobiOddSeries_ne_zero_half (by simp : 0 < Complex.I.im) hθ

/-- Non-vacuity witness confirming the corrected quasi-periodicity identity `ellipticTheta_add_tau`
holds with nonvanishing `ellipticTheta I (1 / 2)`. -/
theorem erratum2_theta_add_tau_valid_at_counterexample_point :
    0 < Complex.I.im ∧
      ellipticTheta Complex.I (1 / 2 + Complex.I) =
        -cexp (-2 * π * Complex.I * (1 / 2 : ℂ) - π * Complex.I * Complex.I) *
          ellipticTheta Complex.I (1 / 2) ∧
      ellipticTheta Complex.I (1 / 2) ≠ 0 := by
  refine ⟨by simp, ellipticTheta_add_tau Complex.I (1 / 2), ?_⟩
  rw [ellipticTheta_def]
  exact EllipticGamma.jacobiOddSeries_ne_zero_half (by simp)

/-- Counterexample to the missing `2 * π * I` in Proposition 3.1 (`χ(τ) = (-1)^n e^α`):
at `τ = I, n = 2, α = π * I`, the nodes `y = ![0, 1 / 2]` satisfy `y 0 - y 1 ∉ Γ_I` and
`y 0 + y 1 - α ∉ Γ_I`, yet the nonzero product `P(z) = [z][z - 1/2]` vanishes at both nodes. -/
theorem erratum2_prop3_1_missing_two_pi_i :
    ∃ (τ α : ℂ) (χ : AddChar (EllipticGamma.periodLattice τ) ℂˣ)
      (y : Fin 2 → ℂ) (P Q : ℂ → ℂ),
      0 < τ.im ∧
      (χ ⟨1, EllipticGamma.one_mem_periodLattice τ⟩ : ℂ) = (-1 : ℂ) ^ 2 ∧
      (χ ⟨τ, EllipticGamma.tau_mem_periodLattice τ⟩ : ℂ) = (-1 : ℂ) ^ 2 * cexp α ∧
      (∀ j k : Fin 2, j ≠ k → y j - y k ∉ EllipticGamma.periodLattice τ) ∧
      (∑ k : Fin 2, y k) - α ∉ EllipticGamma.periodLattice τ ∧
      P ∈ EllipticGamma.thetaSpace τ 2 χ ∧
      Q ∈ EllipticGamma.thetaSpace τ 2 χ ∧
      (∀ j : Fin 2, P (y j) = Q (y j)) ∧ P ≠ Q := by
  have hI : 0 < Complex.I.im := by simp
  let χ : AddChar (EllipticGamma.periodLattice Complex.I) ℂˣ :=
    EllipticGamma.mkPeriodLatticeChar hI.ne' 1 (-1)
  let y : Fin 2 → ℂ := ![0, 1 / 2]
  let P : ℂ → ℂ := fun z ↦ ∏ j : Fin 2, ellipticTheta Complex.I (z - y j)
  have hhalf : (1 / 2 : ℂ) ∉ EllipticGamma.periodLattice Complex.I :=
    notMem_I_of_re_eq (k := 2) (c := 1) (by norm_num) (by decide)
  have hy_sum : ∑ k : Fin 2, y k = 1 / 2 := by rw [Fin.sum_univ_two]; simp [y]
  have hsum_not : (∑ k : Fin 2, y k) - π * Complex.I ∉ EllipticGamma.periodLattice Complex.I := by
    rw [hy_sum]
    refine notMem_periodLattice_I_of_im fun n him ↦ ?_
    have him' : -π = (n : ℝ) := by simpa using him
    have hn1 : (-4 : ℤ) < n := by exact_mod_cast (by linarith [Real.pi_lt_four] : (-4 : ℝ) < n)
    have hn2 : n < (-3 : ℤ) := by exact_mod_cast (by linarith [Real.pi_gt_three] : (n : ℝ) < -3)
    omega
  have hχ1 : (χ ⟨1, EllipticGamma.one_mem_periodLattice Complex.I⟩ : ℂ) = (-1 : ℂ) ^ 2 := by
    simp [χ]
  have hχτ_err : (χ ⟨Complex.I, EllipticGamma.tau_mem_periodLattice Complex.I⟩ : ℂ) =
      (-1 : ℂ) ^ 2 * cexp (π * Complex.I) := by simp [χ, Complex.exp_pi_mul_I]
  have hχτ_true : (χ ⟨Complex.I, EllipticGamma.tau_mem_periodLattice Complex.I⟩ : ℂ) =
      (-1 : ℂ) ^ 2 * cexp (2 * π * Complex.I * ∑ j : Fin 2, y j) := by
    rw [hy_sum, show 2 * π * Complex.I * (1 / 2 : ℂ) = π * Complex.I by ring, hχτ_err]
  refine ⟨Complex.I, π * Complex.I, χ, y, P, 0, hI, hχ1, hχτ_err, ?_, hsum_not, ?_,
    (EllipticGamma.thetaSpace Complex.I 2 χ).zero_mem, ?_, ?_⟩
  · intro j k hjk hmem
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact hhalf (by simpa [y] using (EllipticGamma.periodLattice Complex.I).neg_mem hmem)
    · exact hhalf (by simpa [y] using hmem)
    · exact absurd rfl hjk
  · simpa only [P, ellipticTheta_def] using
      EllipticGamma.prod_jacobiOddSeries_sub_mem_thetaSpace hI y hχ1 hχτ_true
  · intro j; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ellipticTheta_zero])
  · intro hPQ
    have hval := congrFun hPQ (Complex.I / 2)
    simp only [P, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero, Pi.zero_apply, y] at hval
    have h1 : ellipticTheta Complex.I (Complex.I / 2) ≠ 0 := ellipticTheta_ne_zero_of_notMem hI
      (notMem_I_of_im_eq (k := 2) (c := 1) (by simp) (by decide))
    have h2 : ellipticTheta Complex.I (Complex.I / 2 - 1 / 2) ≠ 0 :=
      ellipticTheta_ne_zero_of_notMem hI
        (notMem_I_of_im_eq (k := 2) (c := 1) (by simp) (by decide))
    exact mul_ne_zero h1 h2 hval

/-- Non-vacuity witness for repaired Proposition 3.1 (`felder_schorr_uniqueness`) with the same
character `χ` at `τ = I, n = 2, α = 1 / 2` and non-resonant nodes `y = ![0, 1 / 3]`. -/
theorem erratum2_prop3_1_valid_at_same_char :
    let τ : ℂ := Complex.I
    let α : ℂ := 1 / 2
    let χ : AddChar (EllipticGamma.periodLattice τ) ℂˣ :=
      EllipticGamma.mkPeriodLatticeChar (by simp [τ] : τ.im ≠ 0) 1 (-1)
    let y : Fin 2 → ℂ := ![0, 1 / 3]
    0 < τ.im ∧
      (χ ⟨1, EllipticGamma.one_mem_periodLattice τ⟩ : ℂ) = (-1 : ℂ) ^ 2 ∧
      (χ ⟨τ, EllipticGamma.tau_mem_periodLattice τ⟩ : ℂ) =
        (-1 : ℂ) ^ 2 * cexp (2 * π * Complex.I * α) ∧
      (∀ j k : Fin 2, j ≠ k → y j - y k ∉ EllipticGamma.periodLattice τ) ∧
      (∑ k : Fin 2, y k) - α ∉ EllipticGamma.periodLattice τ ∧
      ∀ P Q : ℂ → ℂ,
        P ∈ EllipticGamma.thetaSpace τ 2 χ →
        Q ∈ EllipticGamma.thetaSpace τ 2 χ →
        (∀ j : Fin 2, P (y j) = Q (y j)) → P = Q := by
  have hI : 0 < Complex.I.im := by simp
  let χ : AddChar (EllipticGamma.periodLattice Complex.I) ℂˣ :=
    EllipticGamma.mkPeriodLatticeChar hI.ne' 1 (-1)
  let y : Fin 2 → ℂ := ![0, 1 / 3]
  have hχ1 : (χ ⟨1, EllipticGamma.one_mem_periodLattice Complex.I⟩ : ℂ) = (-1 : ℂ) ^ 2 := by
    simp [χ]
  have hχτ : (χ ⟨Complex.I, EllipticGamma.tau_mem_periodLattice Complex.I⟩ : ℂ) =
      (-1 : ℂ) ^ 2 * cexp (2 * π * Complex.I * (1 / 2 : ℂ)) := by
    rw [show 2 * π * Complex.I * (1 / 2 : ℂ) = π * Complex.I by ring, Complex.exp_pi_mul_I]
    simp [χ]
  have hthird : (1 / 3 : ℂ) ∉ EllipticGamma.periodLattice Complex.I :=
    notMem_I_of_re_eq (k := 3) (c := 1) (by norm_num) (by decide)
  have hy_sep : ∀ j k : Fin 2, j ≠ k → y j - y k ∉ EllipticGamma.periodLattice Complex.I := by
    intro j k hjk hmem
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact hthird (by simpa [y] using (EllipticGamma.periodLattice Complex.I).neg_mem hmem)
    · exact hthird (by simpa [y] using hmem)
    · exact absurd rfl hjk
  have hy_sum : (∑ k : Fin 2, y k) - (1 / 2 : ℂ) ∉ EllipticGamma.periodLattice Complex.I := by
    rw [Fin.sum_univ_two]
    exact notMem_I_of_re_eq (k := 6) (c := -1) (by simp [y]; norm_num) (by decide)
  exact ⟨hI, hχ1, hχτ, hy_sep, hy_sum, fun P Q hP hQ hev ↦
    felder_schorr_uniqueness hI hχ1 hχτ hP hQ hy_sep hy_sum hev⟩

end Erratum2

/-! ### 3. Erratum 3: Middle RHS dynamical shift in dYBE eq. (25) (\eqref{dYBE}) -/

section Erratum3

private theorem isGenericDynParam_erratum3 :
    IsGenericDynParam Complex.I (1 / 2) (![Complex.I / 2, 0] : Fin 2 → ℂ) := by
  rw [isGenericDynParam_iff]; intro a b hab k
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact notMem_I_of_im_eq (k := 2) (c := 1) (by simp) (by decide)
  · exact notMem_I_of_im_eq (k := 2) (c := -1) (by simp) (by decide)
  · exact absurd rfl hab

private theorem triple_entry_001_collapse
    (A B C : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ)
    (hA : ∀ r : Fin 2 × Fin 2 × Fin 2, r ≠ (0, 0, 1) → A (0, 0, 1) r = 0)
    (hB : ∀ s : Fin 2 × Fin 2 × Fin 2, s.2.1 ≠ 0 → B (0, 0, 1) s = 0)
    (hC : ∀ s : Fin 2 × Fin 2 × Fin 2, s.2.1 = 0 → s ≠ (0, 0, 1) → C s (0, 0, 1) = 0) :
    (A * B * C) (0, 0, 1) (0, 0, 1) =
      A (0, 0, 1) (0, 0, 1) * B (0, 0, 1) (0, 0, 1) * C (0, 0, 1) (0, 0, 1) := by
  have hAB0 : (A * B) (0, 0, 1) (0, 0, 1) = A (0, 0, 1) (0, 0, 1) * B (0, 0, 1) (0, 0, 1) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2) ?_
      (fun hm ↦ absurd (Finset.mem_univ _) hm)
    intro r _ hr; rw [hA r hr, zero_mul]
  rw [Matrix.mul_apply]
  refine (Finset.sum_eq_single ((0, 0, 1) : Fin 2 × Fin 2 × Fin 2) ?_
    (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (congrArg (· * C (0, 0, 1) (0, 0, 1)) hAB0)
  intro s _ hs
  by_cases hs2 : s.2.1 = 0
  · rw [hC s hs2 hs, mul_zero]
  · have hAB : (A * B) (0, 0, 1) s = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun r _ ↦ by
        by_cases hr : r = (0, 0, 1)
        · subst hr; rw [hB s hs2, mul_zero]
        · rw [hA r hr, zero_mul]
    rw [hAB, zero_mul]

private theorem norm_qTheta_neg_exp_pi_ne_norm_qTheta_exp_pi :
    ‖TauCeti.qTheta (cexp (-2 * π)) (-cexp π)‖ ≠
      ‖TauCeti.qTheta (cexp (-2 * π)) (cexp π)‖ := by
  set q : ℂ := cexp (-2 * π)
  set w : ℂ := cexp π
  have hq_real : q = ((Real.exp (-2 * π) : ℝ) : ℂ) := by simp [q, Complex.ofReal_exp]
  have hw_real : w = ((Real.exp π : ℝ) : ℂ) := by simp [w, Complex.ofReal_exp]
  have hq_norm : ‖q‖ < 1 := by
    rw [hq_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  have hw_pos : 1 < Real.exp π := Real.one_lt_exp_iff.mpr Real.pi_pos
  have hprod_ge : 1 ≤ ‖∏' n : ℕ, (1 - q ^ (n + 1) * (-w)) * (1 - q ^ (n + 1) * (-w)⁻¹)‖ := by
    have hm := TauCeti.multipliable_qTheta hq_norm (-w)
    rw [hm.norm_tprod]
    refine le_hasProd_of_le_prod hm.norm.hasProd fun s ↦
      Finset.induction_on s (by simp) fun n s hn ih ↦ ?_
    rw [Finset.prod_insert hn, norm_mul]
    have h1 : 1 ≤ ‖(1 : ℂ) - q ^ (n + 1) * (-w)‖ := by
      have heq : (1 : ℂ) - q ^ (n + 1) * (-w) =
          ((1 + Real.exp (-2 * π) ^ (n + 1) * Real.exp π : ℝ) : ℂ) := by
        rw [hq_real, hw_real]; push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [mul_pos (pow_pos (Real.exp_pos (-2 * π)) (n + 1)) (Real.exp_pos π)]
    have h2 : 1 ≤ ‖(1 : ℂ) - q ^ (n + 1) * (-w)⁻¹‖ := by
      have heq : (1 : ℂ) - q ^ (n + 1) * (-w)⁻¹ =
          ((1 + Real.exp (-2 * π) ^ (n + 1) * (Real.exp π)⁻¹ : ℝ) : ℂ) := by
        rw [hq_real, hw_real]; push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [mul_pos (pow_pos (Real.exp_pos (-2 * π)) (n + 1)) (inv_pos.mpr (Real.exp_pos π))]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) ih
  have hprod_le : ‖∏' n : ℕ, (1 - q ^ (n + 1) * w) * (1 - q ^ (n + 1) * w⁻¹)‖ ≤ 1 := by
    have hm := TauCeti.multipliable_qTheta hq_norm w
    rw [hm.norm_tprod]
    refine hasProd_le_of_prod_le hm.norm.hasProd fun s ↦
      Finset.induction_on s (by simp) fun n s hn ih ↦ ?_
    rw [Finset.prod_insert hn, norm_mul]
    have hpow_le : Real.exp (-2 * π) ^ (n + 1) ≤ Real.exp (-2 * π) := by
      calc Real.exp (-2 * π) ^ (n + 1)
          = Real.exp (-2 * π) * Real.exp (-2 * π) ^ n := by rw [pow_succ']
        _ ≤ Real.exp (-2 * π) * 1 := mul_le_mul_of_nonneg_left
            (pow_le_one₀ (Real.exp_pos _).le
              (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])).le) (Real.exp_pos _).le
        _ = Real.exp (-2 * π) := mul_one _
    have hlt1 : Real.exp (-2 * π) * Real.exp π < 1 := by
      rw [← Real.exp_add, show -2 * π + π = -π by ring, Real.exp_lt_one_iff]
      linarith [Real.pi_pos]
    have hlt2 : Real.exp (-2 * π) * (Real.exp π)⁻¹ < 1 := by
      have ha : Real.exp (-2 * π) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
      have hb : (Real.exp π)⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hw_pos).le
      exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_lt
        ((mul_one (Real.exp (-2 * π))).symm ▸ ha)
    have h1_nn : 0 ≤ 1 - Real.exp (-2 * π) ^ (n + 1) * Real.exp π := by
      linarith [mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos π).le]
    have h2_nn : 0 ≤ 1 - Real.exp (-2 * π) ^ (n + 1) * (Real.exp π)⁻¹ := by
      linarith [mul_le_mul_of_nonneg_right hpow_le (inv_pos.mpr (Real.exp_pos π)).le]
    have h1_le : ‖(1 : ℂ) - q ^ (n + 1) * w‖ ≤ 1 := by
      have heq : (1 : ℂ) - q ^ (n + 1) * w =
          ((1 - Real.exp (-2 * π) ^ (n + 1) * Real.exp π : ℝ) : ℂ) := by
        rw [hq_real, hw_real]; push_cast; rfl
      rw [heq, Complex.norm_real, Real.norm_of_nonneg h1_nn]
      linarith [mul_pos (pow_pos (Real.exp_pos (-2 * π)) (n + 1)) (Real.exp_pos π)]
    have h2_le : ‖(1 : ℂ) - q ^ (n + 1) * w⁻¹‖ ≤ 1 := by
      have heq : (1 : ℂ) - q ^ (n + 1) * w⁻¹ =
          ((1 - Real.exp (-2 * π) ^ (n + 1) * (Real.exp π)⁻¹ : ℝ) : ℂ) := by
        rw [hq_real, hw_real]; push_cast; rfl
      rw [heq, Complex.norm_real, Real.norm_of_nonneg h2_nn]
      linarith [mul_pos (pow_pos (Real.exp_pos (-2 * π)) (n + 1)) (inv_pos.mpr (Real.exp_pos π))]
    have h12 : ‖(1 : ℂ) - q ^ (n + 1) * w‖ * ‖(1 : ℂ) - q ^ (n + 1) * w⁻¹‖ ≤ 1 :=
      (mul_le_mul h1_le h2_le (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    exact (mul_le_mul h12 ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one).trans_eq
      (mul_one 1)
  have hlow : 1 + Real.exp π ≤ ‖TauCeti.qTheta q (-w)‖ := by
    rw [TauCeti.qTheta_def, norm_mul, hw_real]
    have h1w : ‖(1 : ℂ) - (-(↑(Real.exp π) : ℂ))‖ = 1 + Real.exp π := by
      have heq : (1 : ℂ) - (-(↑(Real.exp π) : ℂ)) = ((1 + Real.exp π : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h1w]
    simpa using mul_le_mul_of_nonneg_left hprod_ge (by positivity : 0 ≤ 1 + Real.exp π)
  have hupp : ‖TauCeti.qTheta q w‖ ≤ Real.exp π - 1 := by
    rw [TauCeti.qTheta_def, norm_mul]
    have h1w : ‖(1 : ℂ) - w‖ = Real.exp π - 1 := by
      have heq : (1 : ℂ) - w = ((-(Real.exp π - 1) : ℝ) : ℂ) := by
        rw [hw_real]; push_cast; ring
      rw [heq, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by linarith)]
    rw [h1w]
    have hpos : 0 ≤ Real.exp π - 1 := by linarith
    exact (mul_le_mul_of_nonneg_left (a := Real.exp π - 1) hprod_le hpos).trans_eq (mul_one _)
  intro heq; linarith

/-- Counterexample to the literal dYBE eq. (25) (\eqref{dYBE}) in `IKhigherrank-arxiv.tex`
(line 1305) where the middle RHS factor uses `EllipticDynamicalRMatrix.embed13Shifted`
(`λ - γ h_2`) instead of unshifted `embed13`. -/
theorem erratum3_dybe_rhs_middle_shift_counterexample :
    ∃ (τ γ z₁ z₂ z₃ : ℂ) (lam : Fin 2 → ℂ),
      0 < τ.im ∧ γ ≠ 0 ∧ IsGenericDynParam τ γ lam ∧
      embed23 (ellipticR τ γ z₂ z₃ lam) *
          embed13Shifted (fun μ ↦ ellipticR τ γ z₁ z₃ (lam - Pi.single μ γ)) *
          embed12 (ellipticR τ γ z₁ z₂ lam) ≠
        embed12Shifted (fun μ ↦ ellipticR τ γ z₁ z₂ (lam - Pi.single μ γ)) *
          embed13Shifted (fun μ ↦ ellipticR τ γ z₁ z₃ (lam - Pi.single μ γ)) *
          embed23Shifted (fun μ ↦ ellipticR τ γ z₂ z₃ (lam - Pi.single μ γ)) := by
  let τ : ℂ := Complex.I
  let γ : ℂ := 1 / 2
  let z₁ : ℂ := Complex.I / 4
  let z₂ : ℂ := 0
  let z₃ : ℂ := -Complex.I / 4
  let lam : Fin 2 → ℂ := ![Complex.I / 2, 0]
  have hI : 0 < τ.im := by simp [τ]
  have hlam := isGenericDynParam_erratum3
  refine ⟨τ, γ, z₁, z₂, z₃, lam, hI, by norm_num [γ], hlam, fun hpaper ↦ ?_⟩
  have hL_eq := (ellipticR_dybe τ γ 2 z₁ z₂ z₃ lam hlam).trans hpaper
  have hent := congrArg (fun M ↦ M (0, 0, 1) (0, 0, 1)) hL_eq
  let A := embed12Shifted (fun μ ↦ ellipticR τ γ z₁ z₂ (lam - Pi.single μ γ))
  let B₁ := embed13 (ellipticR τ γ z₁ z₃ lam)
  let B₂ := embed13Shifted (fun μ ↦ ellipticR τ γ z₁ z₃ (lam - Pi.single μ γ))
  let C := embed23Shifted (fun μ ↦ ellipticR τ γ z₂ z₃ (lam - Pi.single μ γ))
  have hA_col : ∀ r : Fin 2 × Fin 2 × Fin 2, r ≠ (0, 0, 1) → A (0, 0, 1) r = 0 := by
    rintro ⟨r₁, r₂, r₃⟩ hr; simp only [A, embed12Shifted_apply]
    split_ifs with h3
    · exact ellipticR_apply_eq_zero τ γ z₁ z₂ _
        (fun h ↦ hr (Prod.ext (Prod.mk.inj h).1.symm (Prod.ext (Prod.mk.inj h).2.symm h3.symm)))
        (fun h ↦ hr (Prod.ext (Prod.mk.inj h).2.symm (Prod.ext (Prod.mk.inj h).1.symm h3.symm)))
    · rfl
  have hB₁_col : ∀ s : Fin 2 × Fin 2 × Fin 2, s.2.1 ≠ 0 → B₁ (0, 0, 1) s = 0 := fun s hs ↦ by
    simp [B₁, embed13_apply, hs.symm]
  have hB₂_col : ∀ s : Fin 2 × Fin 2 × Fin 2, s.2.1 ≠ 0 → B₂ (0, 0, 1) s = 0 := fun s hs ↦ by
    simp [B₂, embed13Shifted_apply, hs.symm]
  have hC_col : ∀ s : Fin 2 × Fin 2 × Fin 2, s.2.1 = 0 → s ≠ (0, 0, 1) → C s (0, 0, 1) = 0 := by
    rintro ⟨s₁, s₂, s₃⟩ hs2 hs; dsimp only at hs2; subst hs2; simp only [C, embed23Shifted_apply]
    split_ifs with h1
    · exact ellipticR_apply_eq_zero τ γ z₂ z₃ _
        (fun h ↦ hs (Prod.ext h1 (Prod.ext rfl (Prod.mk.inj h).2)))
        (fun h ↦ absurd (Prod.mk.inj h).1 (by decide))
    · rfl
  change (A * B₁ * C) (0, 0, 1) (0, 0, 1) = (A * B₂ * C) (0, 0, 1) (0, 0, 1) at hent
  rw [triple_entry_001_collapse A B₁ C hA_col hB₁_col hC_col,
    triple_entry_001_collapse A B₂ C hA_col hB₂_col hC_col] at hent
  have hθ_q : ellipticTheta Complex.I (Complex.I / 4) ≠ 0 := ellipticTheta_ne_zero_of_notMem hI
    (notMem_I_of_im_eq (k := 4) (c := 1) (by simp) (by decide))
  have hθ_hI : ellipticTheta Complex.I (Complex.I / 2) ≠ 0 := ellipticTheta_ne_zero_of_notMem hI
    (notMem_I_of_im_eq (k := 2) (c := 1) (by simp) (by decide))
  have hθ_hIm : ellipticTheta Complex.I (Complex.I / 2 - 1 / 2) ≠ 0 :=
    ellipticTheta_ne_zero_of_notMem hI
      (notMem_I_of_im_eq (k := 2) (c := 1) (by simp) (by decide))
  have hθ_hIp : ellipticTheta Complex.I (Complex.I / 2 + 1 / 2) ≠ 0 :=
    ellipticTheta_ne_zero_of_notMem hI
      (notMem_I_of_im_eq (k := 2) (c := 1) (by simp) (by decide))
  have hlam_s : (lam - (Pi.single 0 γ : Fin 2 → ℂ)) 0 -
      (lam - (Pi.single 0 γ : Fin 2 → ℂ)) 1 = Complex.I / 2 - 1 / 2 := by simp [lam, γ]
  have hlam_s_add : Complex.I / 2 - 1 / 2 + γ = Complex.I / 2 := by simp [γ]
  have hA_ne : A (0, 0, 1) (0, 0, 1) ≠ 0 := by
    simp only [A, embed12Shifted_apply, ↓reduceIte, ellipticR_apply_diag_same]
    exact ellipticTheta_ne_zero_of_notMem hI
      (notMem_I_of_im_eq (k := 4) (c := 1) (by simp [z₁, z₂, γ]) (by decide))
  have hC_ne : C (0, 0, 1) (0, 0, 1) ≠ 0 := by
    simp only [C, embed23Shifted_apply, ↓reduceIte,
      ellipticR_apply_diag_ne _ _ _ _ _ (by decide : (0 : Fin 2) ≠ 1), ellipticAlpha_def]
    rw [hlam_s, show z₂ - z₃ = Complex.I / 4 by simp [z₂, z₃]; ring, hlam_s_add]
    exact div_ne_zero (mul_ne_zero hθ_q hθ_hI) hθ_hIm
  have hB_eq := mul_left_cancel₀ hA_ne (mul_right_cancel₀ hC_ne hent)
  simp only [B₁, B₂, embed13_apply, embed13Shifted_apply, ↓reduceIte,
    ellipticR_apply_diag_ne _ _ _ _ _ (by decide : (0 : Fin 2) ≠ 1), ellipticAlpha_def] at hB_eq
  have hz13 : z₁ - z₃ = Complex.I / 2 := by simp [z₁, z₃]; ring
  have hlam01 : lam 0 - lam 1 = Complex.I / 2 := by simp [lam]
  have hγ_eq : γ = 1 / 2 := rfl
  rw [hz13, hlam01, hlam_s, hlam_s_add, hγ_eq, mul_div_cancel_left₀ _ hθ_hI] at hB_eq
  have hadd1 : ellipticTheta Complex.I (Complex.I / 2 - 1 / 2) =
      -ellipticTheta Complex.I (Complex.I / 2 + 1 / 2) := by
    have h := ellipticTheta_add_one Complex.I (Complex.I / 2 - 1 / 2)
    rw [show (Complex.I / 2 - 1 / 2 + 1 : ℂ) = Complex.I / 2 + 1 / 2 by ring] at h
    linear_combination h
  rw [hadd1] at hB_eq
  have hsq : ellipticTheta Complex.I (Complex.I / 2 + 1 / 2) ^ 2 =
      -(ellipticTheta Complex.I (Complex.I / 2) ^ 2) := by
    have hmul := congrArg (· * ellipticTheta Complex.I (Complex.I / 2 + 1 / 2)) hB_eq
    rw [div_neg, neg_mul, div_mul_cancel₀ _ hθ_hIp] at hmul
    linear_combination hmul
  have hnorm_sq : ‖ellipticTheta Complex.I (Complex.I / 2 + 1 / 2)‖ ^ 2 =
      ‖ellipticTheta Complex.I (Complex.I / 2)‖ ^ 2 := by
    simpa [norm_pow, norm_neg] using congrArg norm hsq
  have hnorm_eq : ‖ellipticTheta Complex.I (Complex.I / 2 + 1 / 2)‖ =
      ‖ellipticTheta Complex.I (Complex.I / 2)‖ := by
    nlinarith [norm_nonneg (ellipticTheta Complex.I (Complex.I / 2 + 1 / 2)),
      norm_nonneg (ellipticTheta Complex.I (Complex.I / 2))]
  obtain ⟨c, hc, hrel⟩ := EllipticGamma.exists_ne_zero_jacobiOddSeries_eq_mul_qTheta hI
  dsimp only [τ] at hrel
  rw [ellipticTheta_def, ellipticTheta_def, hrel, hrel] at hnorm_eq
  have hexp_lhs : cexp (π * Complex.I * (Complex.I / 2 + 1 / 2)) =
      ((Real.exp (-π / 2) : ℝ) : ℂ) * Complex.I := by
    rw [show π * Complex.I * (Complex.I / 2 + 1 / 2) =
          ((-π / 2 : ℝ) : ℂ) + (π / 2 : ℂ) * Complex.I by
        calc π * Complex.I * (Complex.I / 2 + 1 / 2)
            = π * (Complex.I * Complex.I) / 2 + π / 2 * Complex.I := by ring
          _ = ((-π / 2 : ℝ) : ℂ) + (π / 2 : ℂ) * Complex.I := by
              rw [Complex.I_mul_I]; push_cast; ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← Complex.ofReal_exp]
  have hexp_rhs : cexp (π * Complex.I * (Complex.I / 2)) = ((Real.exp (-π / 2) : ℝ) : ℂ) := by
    rw [show π * Complex.I * (Complex.I / 2) = ((-π / 2 : ℝ) : ℂ) by
        calc π * Complex.I * (Complex.I / 2) = π * (Complex.I * Complex.I) / 2 := by ring
          _ = ((-π / 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring,
      Complex.ofReal_exp]
  have hnorm_lhs : ‖cexp (π * Complex.I * (Complex.I / 2 + 1 / 2))‖ = Real.exp (-π / 2) := by
    rw [hexp_lhs, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hnorm_rhs : ‖cexp (π * Complex.I * (Complex.I / 2))‖ = Real.exp (-π / 2) := by
    rw [hexp_rhs, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hq_eq : cexp (2 * π * Complex.I * Complex.I) = cexp (-2 * π) := by
    congr 1; calc 2 * π * Complex.I * Complex.I = 2 * π * (Complex.I * Complex.I) := by ring
      _ = -2 * π := by rw [Complex.I_mul_I]; ring
  have hw1 : cexp (-2 * π * Complex.I * (Complex.I / 2 + 1 / 2)) = -cexp π := by
    rw [show -2 * π * Complex.I * (Complex.I / 2 + 1 / 2) = (π : ℂ) + (-(π * Complex.I)) by
        calc -2 * π * Complex.I * (Complex.I / 2 + 1 / 2)
            = -π * (Complex.I * Complex.I) - π * Complex.I := by ring
          _ = (π : ℂ) + (-(π * Complex.I)) := by rw [Complex.I_mul_I]; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  have hw2 : cexp (-2 * π * Complex.I * (Complex.I / 2)) = cexp π := by
    congr 1; calc -2 * π * Complex.I * (Complex.I / 2) = -π * (Complex.I * Complex.I) := by ring
      _ = π := by rw [Complex.I_mul_I]; ring
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hnorm_lhs, hnorm_rhs, hq_eq, hw1, hw2] at hnorm_eq
  exact norm_qTheta_neg_exp_pi_ne_norm_qTheta_exp_pi
    (mul_left_cancel₀ (mul_pos (norm_pos_iff.mpr hc) (Real.exp_pos _)).ne' hnorm_eq)

/-- Non-vacuity witness confirming `ellipticR_dybe` holds at the exact counterexample point of
`erratum3_dybe_rhs_middle_shift_counterexample`. -/
theorem dybe_valid_at_counterexample_point :
    let τ : ℂ := Complex.I
    let γ : ℂ := 1 / 2
    let z₁ : ℂ := Complex.I / 4
    let z₂ : ℂ := 0
    let z₃ : ℂ := -Complex.I / 4
    let lam : Fin 2 → ℂ := ![Complex.I / 2, 0]
    0 < τ.im ∧ γ ≠ 0 ∧ IsGenericDynParam τ γ lam ∧
      embed12Shifted (fun μ ↦ ellipticR τ γ z₁ z₂ (lam - Pi.single μ γ)) *
          embed13 (ellipticR τ γ z₁ z₃ lam) *
          embed23Shifted (fun μ ↦ ellipticR τ γ z₂ z₃ (lam - Pi.single μ γ)) =
        embed23 (ellipticR τ γ z₂ z₃ lam) *
          embed13Shifted (fun μ ↦ ellipticR τ γ z₁ z₃ (lam - Pi.single μ γ)) *
          embed12 (ellipticR τ γ z₁ z₂ lam) :=
  ⟨by simp, by norm_num, isGenericDynParam_erratum3,
    ellipticR_dybe Complex.I (1 / 2) 2 (Complex.I / 4) 0 (-Complex.I / 4) _
      isGenericDynParam_erratum3⟩

end Erratum3

/-! ### 4. Erratum 4: Missing `+ 1` on `L_{M-1}^{\mathrm{II}}` in Proposition 3.2(3) -/

section Erratum4

private theorem isGenericDynParam_erratum4 :
    IsGenericDynParam Complex.I (1 / 2) (![0, 1 / 3, Complex.I / 2] : Fin 3 → ℂ) := by
  rw [isGenericDynParam_iff]; intro a b hab k hmem
  obtain ⟨m, n, hmn⟩ := EllipticGamma.mem_periodLattice_iff.mp hmem
  have him : ((![0, 1 / 3, Complex.I / 2] : Fin 3 → ℂ) a -
      ![0, 1 / 3, Complex.I / 2] b + (k : ℂ) * (1 / 2 : ℂ)).im = (n : ℝ) := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hmn
  have hre : ((![0, 1 / 3, Complex.I / 2] : Fin 3 → ℂ) a -
      ![0, 1 / 3, Complex.I / 2] b + (k : ℂ) * (1 / 2 : ℂ)).re = (m : ℝ) := by
    simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re hmn
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · have hre' : -(1 / 3 : ℝ) + (k : ℝ) * (1 / 2) = m := by simpa using hre
    have : (6 * m - 3 * k : ℤ) = -2 := by
      exact_mod_cast (by linarith : (6 : ℝ) * m - 3 * k = -2)
    omega
  · have him' : -(1 / 2 : ℝ) = n := by simpa using him
    have : (2 * n : ℤ) = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * n = -1)
    omega
  · have hre' : (1 / 3 : ℝ) + (k : ℝ) * (1 / 2) = m := by simpa using hre
    have : (6 * m - 3 * k : ℤ) = 2 := by
      exact_mod_cast (by linarith : (6 : ℝ) * m - 3 * k = 2)
    omega
  · exact absurd rfl hab
  · have him' : -(1 / 2 : ℝ) = n := by simpa using him
    have : (2 * n : ℤ) = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * n = -1)
    omega
  · have him' : (1 / 2 : ℝ) = n := by simpa using him
    have : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * n = 1)
    omega
  · have him' : (1 / 2 : ℝ) = n := by simpa using him
    have : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * n = 1)
    omega
  · exact absurd rfl hab

private theorem psiEll_L_top_congr {τ γ : ℂ} {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) {L₁ L₂ : ℕ} (hL : L₁ = L₂)
    (z : (p : Fin (m + 1)) → Fin (k p) → ℂ) (w_I : (q : Fin m) → Fin (L_I q) → ℂ)
    (w_II : (q : Fin m) → Fin (L_II q) → ℂ) (w_top : Fin L₁ → ℂ)
    (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → ℂ) :
    psiEll τ γ k L_I L_II L₁ z w_I w_II w_top I lam =
      psiEll τ γ k L_I L_II L₂ z w_I w_II (w_top ∘ Fin.cast hL.symm) I lam := by
  subst hL; rfl

private theorem psiEll_zero_eq_elim0 {τ γ : ℂ} (k : Fin 1 → ℕ) (L_I L_II : Fin 0 → ℕ) (L_top : ℕ)
    (z : (p : Fin 1) → Fin (k p) → ℂ) (w_I : (q : Fin 0) → Fin (L_I q) → ℂ)
    (w_II : (q : Fin 0) → Fin (L_II q) → ℂ) (w_top : Fin L_top → ℂ)
    (I : Fin 1 → Finset ℕ) (lam : Fin 2 → ℂ) :
    psiEll τ γ k L_I L_II L_top z w_I w_II w_top I lam =
      psiEll τ γ k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) L_top z
        (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) w_top I lam := by
  have h1 : L_I = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
  have h2 : L_II = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
  subst h1 h2
  have hw1 : w_I = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
  have hw2 : w_II = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
  rw [hw1, hw2]

private theorem erratum4_hI :
    IsFodaManabeLabel (![1, 2] : Fin 2 → ℕ) ![0] ![0] 2 ![{1}, {1, 2}] := by
  rw [isFodaManabeLabel_iff]
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun q ↦ ?_⟩
  · fin_cases p
    · intro r hr
      have hr1 : r = 1 := by simpa using hr
      rw [hr1]
      simp [totalCoords_def]
    · intro r hr
      have hr12 : r = 1 ∨ r = 2 := by simpa using hr
      rcases hr12 with rfl | rfl <;>
        simp [mem_hatI_iff, leftOffset_def, rightOffset_def, totalCoords_def]
  · fin_cases p <;> decide
  · fin_cases q; simp [hatI_def, leftOffset_def, rightOffset_def, totalCoords_def]

/-- Non-vacuity witness confirming the repaired Case A identity `psiEll_caseA_succ` holds with
`caseAL_II L_II` at the exact counterexample configuration of `erratum4_caseA_missing_succ_LII`. -/
theorem erratum4_caseA_valid_at_counterexample_point :
    let k : Fin 2 → ℕ := ![1, 2]
    let L_I : Fin 1 → ℕ := ![0]
    let L_II : Fin 1 → ℕ := ![0]
    let L' : ℕ := 1
    let I : Fin 2 → Finset ℕ := ![{1}, {1, 2}]
    let τ : ℂ := Complex.I
    let γ : ℂ := 1 / 2
    let lam : Fin 3 → ℂ := ![0, 1 / 3, Complex.I / 2]
    let z : (p : Fin 2) → Fin (k p) → ℂ :=
      fun p a ↦ if p = 0 then 1 / 3 else if a.1 = 0 then 1 / 4 else -1 / 6
    let w_I : (q : Fin 1) → Fin (L_I q) → ℂ :=
      fun q j ↦ False.elim (by fin_cases q; exact Nat.not_lt_zero _ j.2)
    let w_II : (q : Fin 1) → Fin (L_II q) → ℂ :=
      fun q j ↦ False.elim (by fin_cases q; exact Nat.not_lt_zero _ j.2)
    let w_top : Fin (L' + 1) → ℂ := ![Complex.I / 4, -2 / 3]
    let zNew : (p : Fin 2) → Fin (caseAK k p) → ℂ := fun p _ ↦ if p = 0 then 1 / 3 else 1 / 4
    let w_IINew : (q : Fin 1) → Fin (caseAL_II L_II q) → ℂ := fun _ _ ↦ -1 / 6
    let M1 := Fin.last 2
    let c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
    let zM : Fin 2 → ℂ := z (Fin.last 1) ∘ Fin.cast (rfl : k (Fin.last 1) = 1 + 1).symm
    let C := colorCount L_I L_II (L' + 1) (colorOfLabel L_I L_II (L' + 1) I)
      (Fin.last 1) (topRightCoord L_I (L' + 1)) c
    IsFodaManabeLabel k L_I L_II (L' + 1) I ∧
      IsGenericDynParam τ γ lam ∧
      psiEll τ γ k L_I L_II (L' + 1) z w_I w_II w_top I lam =
        (∏ j : Fin L', ellipticTheta τ (zM (Fin.last 1) - w_top j.castSucc)) *
          (∏ a : Fin 1, ellipticTheta τ (zM a.castSucc - zM (Fin.last 1) + γ)) *
          (ellipticTheta τ γ *
            ellipticTheta τ (lam M1 - lam c +
              γ * (((k (Fin.last 1) : ℤ) - ((L' + 1 : ℕ) : ℤ) + (C : ℤ)) : ℂ)) /
            ellipticTheta τ (lam c - lam M1 + γ * ((1 - (C : ℤ)) : ℂ))) *
          psiEll τ γ (caseAK k) L_I (caseAL_II L_II) L' zNew w_I w_IINew (Fin.init w_top)
            (caseALabel L_I (L' + 1) I) lam := by
  refine ⟨erratum4_hI, isGenericDynParam_erratum4, ?_⟩
  let k : Fin 2 → ℕ := ![1, 2]
  let L_I : Fin 1 → ℕ := ![0]
  let L_II : Fin 1 → ℕ := ![0]
  let I : Fin 2 → Finset ℕ := ![{1}, {1, 2}]
  let z : (p : Fin 2) → Fin (k p) → ℂ :=
    fun p a ↦ if p = 0 then 1 / 3 else if a.1 = 0 then 1 / 4 else -1 / 6
  let w_I : (q : Fin 1) → Fin (L_I q) → ℂ :=
    fun q j ↦ False.elim (by fin_cases q; exact Nat.not_lt_zero _ j.2)
  let w_II : (q : Fin 1) → Fin (L_II q) → ℂ :=
    fun q j ↦ False.elim (by fin_cases q; exact Nat.not_lt_zero _ j.2)
  let zNew : (p : Fin 2) → Fin (caseAK k p) → ℂ := fun p _ ↦ if p = 0 then 1 / 3 else 1 / 4
  let w_IINew : (q : Fin 1) → Fin (caseAL_II L_II q) → ℂ := fun _ _ ↦ -1 / 6
  have hmem : topRightCoord L_I 2 ∈ I (Fin.last 1) := by rw [topRightCoord_def]; simp [L_I, I]
  have h1_val : (Fin.cast (rfl : k (Fin.last 1) = 1 + 1).symm (Fin.last 1)).1 = 1 := rfl
  have hz_last : z (Fin.last 1) (Fin.cast (rfl : k (Fin.last 1) = 1 + 1).symm (Fin.last 1)) =
      -1 / 6 := by
    dsimp only [z]; rw [ite_eq_right (by decide), ite_eq_right (by rw [h1_val]; decide)]
  have hw : (![Complex.I / 4, -2 / 3] : Fin 2 → ℂ) (Fin.last 1) =
      z (Fin.last 1) (Fin.cast (rfl : k (Fin.last 1) = 1 + 1).symm (Fin.last 1)) - 1 / 2 := by
    rw [hz_last]; simp; norm_num
  refine psiEll_caseA_succ (by simp) k 1 rfl L_I L_II 1 z w_I w_II ![Complex.I / 4, -2 / 3] I
    isGenericDynParam_erratum4 erratum4_hI hmem hw zNew ?_ ?_ w_IINew ?_ (fun q ↦ Fin.elim0 q)
  · intro a b hab
    have ha0 : a.1 = 0 := by
      have hlt : a.1 < 1 := lt_of_lt_of_eq a.isLt (by rw [caseAK_last]; rfl)
      omega
    simp [zNew, z, hab.symm.trans ha0]
  · intro q _ _ _; fin_cases q; rfl
  · intro idx idx' _
    have hLII0 : L_II (Fin.last 0) = 0 := rfl
    have h0 : idx' = (0 : Fin (L_II (Fin.last 0) + 1)) :=
      Fin.ext (by have hlt := lt_of_lt_of_eq idx'.isLt (congrArg (· + 1) hLII0); omega)
    rw [h0, Fin.cons_zero]
    dsimp only [w_IINew, z]
    rw [ite_eq_right (by decide)]
    split_ifs with hif
    · exfalso; simp only [Fin.val_cast] at hif; exact absurd hif (by decide)
    · rfl

/-- Genuine $\mathfrak{gl}_3$ counterexample showing Proposition 3.2(3) fails when
$L_{M-1}^{\mathrm{II}}$ is not incremented to $L_{M-1}^{\mathrm{II}} + 1$ (`caseAL_II L_II`):
the Case A LHS vanishes while the unincremented RHS is nonzero, whereas the repaired identity
with `caseAL_II L_II` holds. -/
theorem erratum4_caseA_missing_succ_LII :
    let k : Fin 2 → ℕ := ![1, 2]
    let L_I : Fin 1 → ℕ := ![0]
    let L_II : Fin 1 → ℕ := ![0]
    let L' : ℕ := 1
    let I : Fin 2 → Finset ℕ := ![{1}, {1, 2}]
    let τ : ℂ := Complex.I
    let γ : ℂ := 1 / 2
    let lam : Fin 3 → ℂ := ![0, 1 / 3, Complex.I / 2]
    caseAL_II L_II (Fin.last 0) ≠ L_II (Fin.last 0) ∧
      ∃ (z : (p : Fin 2) → Fin (k p) → ℂ)
        (w_I : (q : Fin 1) → Fin (L_I q) → ℂ)
        (w_II : (q : Fin 1) → Fin (L_II q) → ℂ)
        (w_top : Fin (L' + 1) → ℂ)
        (zNew : (p : Fin 2) → Fin (caseAK k p) → ℂ)
        (w_IINew : (q : Fin 1) → Fin (caseAL_II L_II q) → ℂ),
        IsFodaManabeLabel k L_I L_II (L' + 1) I ∧
        IsGenericDynParam τ γ lam ∧
        w_top (Fin.last L') =
          z (Fin.last 1) (Fin.cast (rfl : k (Fin.last 1) = 1 + 1).symm (Fin.last 1)) - γ ∧
        let M1 := Fin.last 2
        let c := colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L'))
        let zM : Fin 2 → ℂ := z (Fin.last 1) ∘ Fin.cast (rfl : k (Fin.last 1) = 1 + 1).symm
        let C := colorCount L_I L_II (L' + 1) (colorOfLabel L_I L_II (L' + 1) I)
          (Fin.last 1) (topRightCoord L_I (L' + 1)) c
        let prefactor :=
          (∏ j : Fin L', ellipticTheta τ (zM (Fin.last 1) - w_top j.castSucc)) *
            (∏ a : Fin 1, ellipticTheta τ (zM a.castSucc - zM (Fin.last 1) + γ)) *
            (ellipticTheta τ γ *
              ellipticTheta τ (lam M1 - lam c +
                γ * (((k (Fin.last 1) : ℤ) - ((L' + 1 : ℕ) : ℤ) + (C : ℤ)) : ℂ)) /
              ellipticTheta τ (lam c - lam M1 + γ * ((1 - (C : ℤ)) : ℂ)))
        let lhs := psiEll τ γ k L_I L_II (L' + 1) z w_I w_II w_top I lam
        let rhsUninc := prefactor * psiEll τ γ (caseAK k) L_I L_II L' zNew w_I w_II
          (Fin.init w_top) (caseALabel L_I (L' + 1) I) lam
        let rhsInc := prefactor * psiEll τ γ (caseAK k) L_I (caseAL_II L_II) L'
          zNew w_I w_IINew (Fin.init w_top) (caseALabel L_I (L' + 1) I) lam
        lhs = 0 ∧ rhsUninc ≠ 0 ∧ lhs ≠ rhsUninc ∧ lhs = rhsInc := by
  let k : Fin 2 → ℕ := ![1, 2]
  let L_I : Fin 1 → ℕ := ![0]
  let L_II : Fin 1 → ℕ := ![0]
  let I : Fin 2 → Finset ℕ := ![{1}, {1, 2}]
  let τ : ℂ := Complex.I
  let γ : ℂ := 1 / 2
  let lam : Fin 3 → ℂ := ![0, 1 / 3, Complex.I / 2]
  have hI_tau : 0 < τ.im := by simp [τ]
  have hk : k (Fin.last 1) = 1 + 1 := rfl
  have hLII_ne : caseAL_II L_II (Fin.last 0) ≠ L_II (Fin.last 0) := by
    rw [caseAL_II_last]; omega
  let z : (p : Fin 2) → Fin (k p) → ℂ :=
    fun p a ↦ if p = 0 then 1 / 3 else if a.1 = 0 then 1 / 4 else -1 / 6
  let w_I : (q : Fin 1) → Fin (L_I q) → ℂ :=
    fun q j ↦ False.elim (by fin_cases q; exact Nat.not_lt_zero _ j.2)
  let w_II : (q : Fin 1) → Fin (L_II q) → ℂ :=
    fun q j ↦ False.elim (by fin_cases q; exact Nat.not_lt_zero _ j.2)
  let w_top : Fin 2 → ℂ := ![Complex.I / 4, -2 / 3]
  let zNew : (p : Fin 2) → Fin (caseAK k p) → ℂ := fun p _ ↦ if p = 0 then 1 / 3 else 1 / 4
  let w_IINew : (q : Fin 1) → Fin (caseAL_II L_II q) → ℂ := fun _ _ ↦ -1 / 6
  have hlam : IsGenericDynParam τ γ lam := isGenericDynParam_erratum4
  have hmem : topRightCoord L_I 2 ∈ I (Fin.last 1) := by rw [topRightCoord_def]; simp [L_I, I]
  have h0_val : (Fin.cast hk.symm (0 : Fin 1).castSucc).1 = 0 := rfl
  have h1_val : (Fin.cast hk.symm (Fin.last 1)).1 = 1 := rfl
  have hz_fst : z (Fin.last 1) (Fin.cast hk.symm (0 : Fin 1).castSucc) = 1 / 4 := by
    dsimp only [z]; rw [ite_eq_right (by decide), ite_eq_left h0_val]
  have hz_last : z (Fin.last 1) (Fin.cast hk.symm (Fin.last 1)) = -1 / 6 := by
    dsimp only [z]; rw [ite_eq_right (by decide), ite_eq_right (by rw [h1_val]; decide)]
  have hw : w_top (Fin.last 1) = z (Fin.last 1) (Fin.cast hk.symm (Fin.last 1)) - γ := by
    rw [hz_last]; simp [w_top, γ]; norm_num
  have hcaseA := erratum4_caseA_valid_at_counterexample_point.2.2
  dsimp only at hcaseA
  have hI_inc : IsFodaManabeLabel (caseAK k) L_I (caseAL_II L_II) 1 (caseALabel L_I 2 I) :=
    isFodaManabeLabel_caseALabel L_I L_II I (by omega) hmem erratum4_hI
  have hmem_inc : topRightCoord L_I 1 ∈ caseALabel L_I 2 I (Fin.last 1) := by
    rw [topRightCoord_def, caseALabel_last, topRightCoord_def]; simp [L_I, I]
  have hk_inc : (caseAK k) (Fin.last 1) = 1 := by rw [caseAK_last]; simp [k]
  have hinitLbl : initCondLabel L_I 1 (caseALabel L_I 2 I) 0 = {1} := by
    rw [initCondLabel_def]; simp [topRightCoord_def, caseALabel_def, L_I, I]
  have hinit_inc := psiEll_initCond hI_tau (caseAK k) hk_inc L_I (caseAL_II L_II) 0 zNew w_I
    w_IINew (Fin.init w_top) (caseALabel L_I 2 I) hlam hI_inc hmem_inc
  dsimp only at hinit_inc
  have hlhs_zero : psiEll τ γ k L_I L_II 2 z w_I w_II w_top I lam = 0 := by
    rw [hcaseA, hinit_inc]
    have hLtop_inc : initL_top L_I (caseAL_II L_II) = 2 := by
      rw [initL_top_def, caseAL_II_last]; simp [L_I, L_II]
    have hI_bot := isFodaManabeLabel_initCondLabel (by omega) hI_inc hk_inc hmem_inc
    rw [hLtop_inc] at hI_bot
    have hnot_bot : topRightCoord (initL_I L_I) 2 ∉
        initCondLabel L_I 1 (caseALabel L_I 2 I) (Fin.last 0) := by
      rw [Fin.last_zero, hinitLbl, topRightCoord_def]; simp
    rw [psiEll_L_top_congr _ _ _ hLtop_inc, psiEll_caseB _ _ _ _ _ _ _ _ _ _ _ _ hI_bot hnot_bot]
    have hprod_zero :
        (∏ a : Fin ((initK (caseAK k)) (Fin.last 0)),
          ellipticTheta τ
            (zNew (Fin.last 0).castSucc (Fin.cast (initK_apply (caseAK k) (Fin.last 0)) a) -
              ((mergedVarFin (w_I (Fin.last 0))
                (fun _ : Fin 1 ↦ zNew (Fin.last 1) (Fin.cast hk_inc.symm 0))
                (w_IINew (Fin.last 0)) ∘ Fin.cast (initL_top_def L_I (caseAL_II L_II))) ∘
                Fin.cast hLtop_inc.symm) (Fin.last 1) - γ)) = 0 := by
      let a0 : Fin (initK (caseAK k) (Fin.last 0)) :=
        ⟨0, by rw [initK_apply, caseAK_castSucc]; simp [k]⟩
      refine Finset.prod_eq_zero (Finset.mem_univ a0) ?_
      let j0 : Fin (caseAL_II L_II (Fin.last 0)) := ⟨0, by rw [caseAL_II_last]; omega⟩
      have hj0 : j0.1 = 0 := rfl
      have hLII1 : caseAL_II L_II (Fin.last 0) = 1 := by rw [caseAL_II_last]; rfl
      have hidx : Fin.cast (initL_top_def L_I (caseAL_II L_II))
          (Fin.cast hLtop_inc.symm (Fin.last 1)) =
          ⟨L_I (Fin.last 0) + 1 + j0.1, by
            have hlt : L_I (Fin.last 0) + 1 + j0.1 < L_I (Fin.last 0) + 1 + 1 := by
              rw [hj0]; simp [L_I]
            exact lt_of_lt_of_eq hlt
              (congrArg (fun x ↦ L_I (Fin.last 0) + 1 + x) hLII1.symm)⟩ :=
        Fin.ext rfl
      have hm1 : mergedVarFin (w_I (Fin.last 0))
          (fun _ : Fin 1 ↦ zNew (Fin.last 1) (Fin.cast hk_inc.symm 0))
          (w_IINew (Fin.last 0)) (Fin.cast (initL_top_def L_I (caseAL_II L_II))
            (Fin.cast hLtop_inc.symm (Fin.last 1))) = w_IINew (Fin.last 0) j0 := by
        rw [hidx, mergedVarFin_right]
      simp only [Function.comp_apply, hm1]
      have harg0 : zNew (Fin.last 0).castSucc
          (Fin.cast (initK_apply (caseAK k) (Fin.last 0)) a0) -
          w_IINew (Fin.last 0) j0 - γ = 0 := by
        simp [zNew, w_IINew, γ]; norm_num
      rw [harg0, ellipticTheta_zero]
    rw [hprod_zero, zero_mul, mul_zero, mul_zero]
  have hc_val : colorOfLabel L_I L_II 2 I (topSiteCoord L_I (Fin.last 1)) = 1 := by
    ext; rw [colorOfLabel_def, coordLayer_topSiteCoord]
    rw [show topSiteCoord L_I (Fin.last 1) = 2 by simp [topSiteCoord_def, leftOffset_def, L_I],
      Finset.card_filter, Fin.sum_univ_two]
    simp [I]
  have hcol1 : colorOfLabel L_I L_II 2 I 1 = 0 := by
    have hts : topSiteCoord L_I (0 : Fin 2) = 1 := by simp [topSiteCoord_def, leftOffset_def, L_I]
    have hc : colorOfLabel L_I L_II 2 I (topSiteCoord L_I (0 : Fin 2)) = 0 := by
      ext; rw [colorOfLabel_def, coordLayer_topSiteCoord, hts, Finset.card_filter,
        Fin.sum_univ_two]
      simp [I]
    rwa [hts] at hc
  have hcol2 : colorOfLabel L_I L_II 2 I 2 = 1 := by
    simpa [topSiteCoord_def, leftOffset_def, L_I] using hc_val
  have hC_val : colorCount L_I L_II 2 (colorOfLabel L_I L_II 2 I) (Fin.last 1)
      (topRightCoord L_I 2) 1 = 1 := by
    rw [colorCount_def, hatI_last, leftOffset_last, topRightCoord_def]
    have hL0 : ∑ q : Fin 1, L_I q = 0 := by simp [L_I]
    rw [hL0, zero_add, show Finset.Icc 1 2 = {1, 2} from by decide]
    have hf : ({1, 2} : Finset ℕ).filter
        (fun j ↦ j ≤ 2 ∧ colorOfLabel L_I L_II 2 I j = 1) = {2} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, _, hc⟩
        · rw [hcol1] at hc; exact absurd hc (by decide)
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, le_rfl, hcol2⟩
    rw [hf, Finset.card_singleton]
  have hpreA_ne :
      (∏ j : Fin 1,
          ellipticTheta τ
            ((z (Fin.last 1) ∘ Fin.cast hk.symm) (Fin.last 1) - w_top j.castSucc)) *
        (∏ a : Fin 1,
          ellipticTheta τ
            ((z (Fin.last 1) ∘ Fin.cast hk.symm) a.castSucc -
              (z (Fin.last 1) ∘ Fin.cast hk.symm) (Fin.last 1) + γ)) *
        (ellipticTheta τ γ *
          ellipticTheta τ (lam (Fin.last 2) -
            lam (colorOfLabel L_I L_II 2 I (topSiteCoord L_I (Fin.last 1))) +
            γ * (((k (Fin.last 1) : ℤ) - ((2 : ℕ) : ℤ) +
              (colorCount L_I L_II 2 (colorOfLabel L_I L_II 2 I) (Fin.last 1)
                (topRightCoord L_I 2)
                (colorOfLabel L_I L_II 2 I (topSiteCoord L_I (Fin.last 1))) : ℤ)) : ℂ)) /
          ellipticTheta τ (lam (colorOfLabel L_I L_II 2 I (topSiteCoord L_I (Fin.last 1))) -
            lam (Fin.last 2) +
            γ * ((1 - (colorCount L_I L_II 2 (colorOfLabel L_I L_II 2 I) (Fin.last 1)
              (topRightCoord L_I 2)
              (colorOfLabel L_I L_II 2 I (topSiteCoord L_I (Fin.last 1))) : ℤ)) : ℂ))) ≠ 0 := by
    rw [hc_val, hC_val, Fin.prod_univ_one, Fin.prod_univ_one]
    dsimp only [Function.comp_apply]
    rw [hz_last, hz_fst]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (div_ne_zero (mul_ne_zero ?_ ?_) ?_)
    · exact ellipticTheta_ne_zero_of_notMem hI_tau
        (notMem_I_of_im_eq (k := 4) (c := -1) (by simp [w_top]) (by decide))
    · exact ellipticTheta_ne_zero_of_notMem hI_tau
        (notMem_I_of_re_eq (k := 12) (c := 11) (by simp [γ]; norm_num) (by decide))
    · exact ellipticTheta_ne_zero_of_notMem hI_tau
        (notMem_I_of_re_eq (k := 2) (c := 1) (by simp [γ]) (by decide))
    · exact ellipticTheta_ne_zero_of_notMem hI_tau
        (notMem_I_of_im_eq (k := 2) (c := 1) (by simp [lam]; norm_num) (by decide))
    · exact ellipticTheta_ne_zero_of_notMem hI_tau
        (notMem_I_of_im_eq (k := 2) (c := -1) (by simp [lam]) (by decide))
  have hI_uninc : IsFodaManabeLabel (caseAK k) L_I L_II 1 (caseALabel L_I 2 I) := by
    rw [isFodaManabeLabel_iff]; refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun q ↦ ?_⟩
    · fin_cases p <;>
        simp [hatI_def, leftOffset_def, rightOffset_def, totalCoords_def, caseALabel_def,
          topRightCoord_def, L_I, L_II, I]
    · fin_cases p <;>
        simp [caseAK_def, caseALabel_def, topRightCoord_def, k, L_I, I]
    · fin_cases q;
        simp [hatI_def, leftOffset_def, rightOffset_def, totalCoords_def, caseALabel_def,
          topRightCoord_def, L_I, L_II, I]
  have hinit_uninc := psiEll_initCond hI_tau (caseAK k) hk_inc L_I L_II 0 zNew w_I w_II
    (Fin.init w_top) (caseALabel L_I 2 I) hlam hI_uninc hmem_inc
  dsimp only at hinit_uninc
  have hc'_val :
      colorOfLabel L_I L_II 1 (caseALabel L_I 2 I) (topSiteCoord L_I (Fin.last 0)) = 0 := by
    ext; rw [colorOfLabel_def, coordLayer_topSiteCoord]
    rw [show topSiteCoord L_I (Fin.last 0) = 1 by simp [topSiteCoord_def, leftOffset_def, L_I],
      Finset.card_filter, Fin.sum_univ_two]
    simp [caseALabel_def, topRightCoord_def, L_I, I]
  have hpreInit_ne :
      ellipticTheta τ γ *
        ellipticTheta τ (zNew (Fin.last 1) (Fin.cast hk_inc.symm 0) -
          (Fin.init w_top) (Fin.last 0) + lam (Fin.last 2) -
          lam (colorOfLabel L_I L_II 1 (caseALabel L_I 2 I) (topSiteCoord L_I (Fin.last 0))) -
          γ * ((0 : ℕ) : ℂ)) /
        ellipticTheta τ (lam (colorOfLabel L_I L_II 1 (caseALabel L_I 2 I)
          (topSiteCoord L_I (Fin.last 0))) - lam (Fin.last 2)) ≠ 0 := by
    rw [hc'_val]
    refine div_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact ellipticTheta_ne_zero_of_notMem hI_tau
        (notMem_I_of_re_eq (k := 2) (c := 1) (by simp [γ]) (by decide))
    · exact ellipticTheta_ne_zero_of_notMem hI_tau
        (notMem_I_of_im_eq (k := 4) (c := 1) (by simp [zNew, Fin.init_def, w_top, lam]; norm_num)
          (by decide))
    · exact ellipticTheta_ne_zero_of_notMem hI_tau
        (notMem_I_of_im_eq (k := 2) (c := -1) (by simp [lam]) (by decide))
  have hinner_ne :
      psiEll τ γ (initK (caseAK k)) (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
        (fun q a ↦ zNew q.castSucc (Fin.cast (initK_apply (caseAK k) q) a))
        (fun q j ↦ w_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
        (fun q j ↦ w_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
        (mergedVarFin (w_I (Fin.last 0))
          (fun _ : Fin 1 ↦ zNew (Fin.last 1) (Fin.cast hk_inc.symm 0)) (w_II (Fin.last 0)) ∘
          Fin.cast (initL_top_def L_I L_II))
        (initCondLabel L_I 1 (caseALabel L_I 2 I))
        (Fin.init (shiftedLambdaOfColor γ L_I
          (colorOfLabel L_I L_II 1 (caseALabel L_I 2 I)) lam 0)) ≠ 0 := by
    have hLtop1 : initL_top L_I L_II = 1 := by rw [initL_top_def]; simp [L_I, L_II]
    have hI0 := isFodaManabeLabel_initCondLabel (by omega) hI_uninc hk_inc hmem_inc
    have hLI_e : initL_I L_I = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
    have hLII_e : initL_II L_II = fun q ↦ Fin.elim0 q := funext fun q ↦ Fin.elim0 q
    rw [hLtop1, hLI_e, hLII_e] at hI0
    have hk0_init : initK (caseAK k) 0 = 1 := by rw [initK_apply, caseAK_castSucc]; rfl
    have hmem0 : 1 ∈ initCondLabel L_I 1 (caseALabel L_I 2 I) 0 := by rw [hinitLbl]; decide
    have hlam_init : IsGenericDynParam τ γ
        (Fin.init (shiftedLambdaOfColor γ L_I
          (colorOfLabel L_I L_II 1 (caseALabel L_I 2 I)) lam 0)) := by
      have hsh : shiftedLambdaOfColor γ L_I (colorOfLabel L_I L_II 1 (caseALabel L_I 2 I)) lam 0 =
          lam := by
        rw [shiftedLambdaOfColor_def, shiftedLambda_def]
        have hsum : (∑ q : Fin 1, if (0 : Fin 2) ≤ q.castSucc then
            ∑ j : Fin (L_I q), (Pi.single (colorOfLabel L_I L_II 1 (caseALabel L_I 2 I)
              (leftSiteCoord L_I q j)) γ : Fin 3 → ℂ) else 0) = 0 := by
          rw [Fin.sum_univ_one]; simp [show L_I 0 = 0 by rfl]
        rw [hsum, add_zero]
      rw [hsh]; exact hlam.init
    have hlam0_eq :
        Fin.init (shiftedLambdaOfColor γ L_I
          (colorOfLabel L_I L_II 1 (caseALabel L_I 2 I)) lam 0) 0 = 0 := by
      simp [shiftedLambdaOfColor_def, shiftedLambda_def, Fin.init_def, L_I, lam]
    have hlam1_eq :
        Fin.init (shiftedLambdaOfColor γ L_I
          (colorOfLabel L_I L_II 1 (caseALabel L_I 2 I)) lam 0) 1 = 1 / 3 := by
      simp [shiftedLambdaOfColor_def, shiftedLambda_def, Fin.init_def, L_I, lam]
    rw [psiEll_L_top_congr _ _ _ hLtop1, psiEll_zero_eq_elim0,
      psiEll_zero_initCond hI_tau _ hk0_init 0 _ _ _ hlam_init hI0 hmem0,
      Fin.prod_univ_zero, mul_one]
    have hidx : Fin.cast (initL_top_def L_I L_II) (Fin.cast hLtop1.symm (Fin.last 0)) =
        ⟨L_I (Fin.last 0) + (0 : Fin 1).1, by simp [L_I, L_II]⟩ := Fin.ext rfl
    have hm : ((mergedVarFin (w_I (Fin.last 0))
        (fun _ : Fin 1 ↦ zNew (Fin.last 1) (Fin.cast hk_inc.symm 0)) (w_II (Fin.last 0)) ∘
        Fin.cast (initL_top_def L_I L_II)) ∘ Fin.cast hLtop1.symm) (Fin.last 0) = 1 / 4 := by
      dsimp only [Function.comp_apply]
      rw [hidx, mergedVarFin_mid]
      simp [zNew]
    have hz0 : zNew (0 : Fin 1).castSucc
        (Fin.cast (initK_apply (caseAK k) 0) (Fin.cast hk0_init.symm 0)) = 1 / 3 := by
      simp [zNew]
    rw [hm, hlam0_eq, hlam1_eq, hz0]
    refine div_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact ellipticTheta_ne_zero_of_notMem hI_tau
        (notMem_I_of_re_eq (k := 2) (c := 1) (by simp [γ]) (by decide))
    · exact ellipticTheta_ne_zero_of_notMem hI_tau
        (notMem_I_of_re_eq (k := 12) (c := 5) (by simp [γ]; norm_num) (by decide))
    · exact ellipticTheta_ne_zero_of_notMem hI_tau
        (notMem_I_of_re_eq (k := 3) (c := -1) (by norm_num) (by decide))
  have hRHS_uninc_ne :
      ((∏ j : Fin 1,
          ellipticTheta τ ((z (Fin.last 1) ∘ Fin.cast hk.symm) (Fin.last 1) - w_top j.castSucc)) *
        (∏ a : Fin 1,
          ellipticTheta τ
            ((z (Fin.last 1) ∘ Fin.cast hk.symm) a.castSucc -
              (z (Fin.last 1) ∘ Fin.cast hk.symm) (Fin.last 1) + γ)) *
        (ellipticTheta τ γ *
          ellipticTheta τ (lam (Fin.last 2) -
            lam (colorOfLabel L_I L_II 2 I (topSiteCoord L_I (Fin.last 1))) +
            γ * (((k (Fin.last 1) : ℤ) - ((2 : ℕ) : ℤ) +
              (colorCount L_I L_II 2 (colorOfLabel L_I L_II 2 I) (Fin.last 1)
                (topRightCoord L_I 2)
                (colorOfLabel L_I L_II 2 I (topSiteCoord L_I (Fin.last 1))) : ℤ)) : ℂ)) /
          ellipticTheta τ (lam (colorOfLabel L_I L_II 2 I (topSiteCoord L_I (Fin.last 1))) -
            lam (Fin.last 2) +
            γ * ((1 - (colorCount L_I L_II 2 (colorOfLabel L_I L_II 2 I) (Fin.last 1)
              (topRightCoord L_I 2)
              (colorOfLabel L_I L_II 2 I (topSiteCoord L_I (Fin.last 1))) : ℤ)) : ℂ)))) *
        psiEll τ γ (caseAK k) L_I L_II 1 zNew w_I w_II (Fin.init w_top)
          (caseALabel L_I 2 I) lam ≠ 0 := by
    rw [hinit_uninc, Fin.prod_univ_zero, mul_one]
    exact mul_ne_zero hpreA_ne (mul_ne_zero hpreInit_ne hinner_ne)
  refine ⟨hLII_ne, z, w_I, w_II, w_top, zNew, w_IINew, erratum4_hI, hlam, hw, hlhs_zero,
    hRHS_uninc_ne, ?_, hcaseA⟩
  rw [hlhs_zero]; exact hRHS_uninc_ne.symm

end Erratum4

end Papers.arxiv_2412_13561
