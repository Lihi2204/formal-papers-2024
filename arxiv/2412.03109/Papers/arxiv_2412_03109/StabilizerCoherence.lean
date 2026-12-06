module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, "Pauli quantum computing:
   $I$ as $|0\rangle$ and $X$ as $|1\rangle$", arXiv:2412.03109,
   https://arxiv.org/abs/2412.03109. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03109.Lindblad
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace

/-!
# Frustration-Free Stabilizer Preparation & Steady Coherence (Section 3.1, Part 2)

This module completes Section 3.1 (`\label{example1}`, `main.tex:205`) of Zhong-Xia Shang,
*"Pauli quantum computing: $I$ as $|0\rangle$ and $X$ as $|1\rangle$"* (`arXiv:2412.03109`),
formalizing frustration-free stabilizer ground-state convergence, the $2^{n-m}$ ground-subspace
dimension, and density matrix stabilizer coherence (along with the non-Hermitian counterexample).

## Main definitions

* `singleStabilizerProjector`, `stabilizerProjector`, `stabilizerGroupElem`: commuting stabilizer
  ground-subspace projectors $\Pi_g = \prod_k \frac{I - P_k}{2}$ (`main.tex:205`).
* `coherenceObservable`: Hermitianized coherence operator
  $|0\rangle\langle 1| \otimes O + |1\rangle\langle 0| \otimes O^\dagger$ (reducing to
  $X \otimes O$ when $O = O^\dagger$).

## Main results

* `exp_commuting_pauli_eq_prod`, `tendsto_pqcMap_frustrationFree`: exact product formula and
  asymptotic convergence to $\Pi_g |\psi_{S,0}\rangle$ for frustration-free commuting Pauli
  Hamiltonians with $\lambda_k > 0$.
* `stabilizerProjector_trace`, `finrank_stabilizerGroundSubspace`: trace and complex dimension
  $2^{n-m}$ of the ground subspace for $m \le n$ independent commuting stabilizer generators.
* `hasDerivAt_trace_coherenceObservable_eq_zero`, `hasDerivAt_trace_pauliX_coherence_eq_zero`:
  steady-state density matrix stabilizer coherence, plus `nonHermitian_coherence_not_steady`
  (Formalization Note on `main.tex:205`).
-/

public section

namespace Papers.arxiv_2412_03109

open Matrix Finset Filter Cslib.Quantum Cslib.BitString
open scoped Kronecker ComplexOrder Topology

/-! ### Frustration-free stabilizer preparation & ground-subspace dimension (`main.tex:205`) -/

/-- Single stabilizer projector $\Pi_k = \frac{1}{2}(I - P_k)$ onto the $+1$ eigenspace of
$-P_k$. -/
noncomputable def singleStabilizerProjector {n : ℕ} (P : SignedPauli n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (2⁻¹ : ℂ) • ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - P.matrix)

theorem singleStabilizerProjector_mul_self {n : ℕ} (P : SignedPauli n) :
    singleStabilizerProjector P * singleStabilizerProjector P = singleStabilizerProjector P := by
  simp only [singleStabilizerProjector, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, P.matrix_mul_self]
  ext y x
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem singleStabilizerProjector_isHermitian {n : ℕ} (P : SignedPauli n) :
    (singleStabilizerProjector P).IsHermitian := by
  rw [IsHermitian, singleStabilizerProjector, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_one, P.matrix_isHermitian.eq]
  have hstar : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
  rw [hstar]

private theorem commute_singleStabilizerProjector {n : ℕ} {P Q : SignedPauli n}
    (h : Commute P.matrix Q.matrix) :
    Commute (singleStabilizerProjector P) (singleStabilizerProjector Q) := by
  unfold singleStabilizerProjector
  have h1 : Commute (1 - P.matrix) (1 - Q.matrix) :=
    (Commute.one_left (1 - Q.matrix)).sub_left ((Commute.one_right P.matrix).sub_right h)
  exact (h1.smul_left (2⁻¹ : ℂ)).smul_right (2⁻¹ : ℂ)

/-- Ground-subspace projector $\Pi_g = \prod_{k=0}^{m-1} \frac{1}{2}(I - P_k)$ for a list of
Pauli terms `P : Fin m → SignedPauli n` (`main.tex:205`). -/
noncomputable def stabilizerProjector {n m : ℕ} (P : Fin m → SignedPauli n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (List.finRange m).foldl (fun acc k => acc * singleStabilizerProjector (P k)) 1

private theorem foldl_mul_comm_eq {α : Type*} {ι : Type*} [Monoid α]
    (f : ι → α) (l : List ι) (a : α) :
    l.foldl (fun acc i => acc * f i) a = a * l.foldl (fun acc i => acc * f i) 1 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (a * f x), ih (f x), mul_assoc]

private theorem foldl_commute_of_commute {α ι : Type*} [Monoid α]
    (f : ι → α) (l : List ι) (x : α) (hx : ∀ i ∈ l, Commute x (f i)) :
    Commute x (l.foldl (fun acc i => acc * f i) 1) := by
  induction l with
  | nil => exact Commute.one_right x
  | cons a as ih =>
    simp only [List.foldl_cons, one_mul]
    rw [foldl_mul_comm_eq]
    exact (hx a (List.mem_cons_self ..)).mul_right
      (ih fun i hi => hx i (List.mem_cons_of_mem a hi))

private theorem foldl_mul_self_of_idemp_comm {α ι : Type*} [Monoid α]
    (f : ι → α) (l : List ι) (hidemp : ∀ i ∈ l, f i * f i = f i)
    (hcomm : ∀ i ∈ l, ∀ j ∈ l, Commute (f i) (f j)) :
    l.foldl (fun acc i => acc * f i) 1 * l.foldl (fun acc i => acc * f i) 1 =
      l.foldl (fun acc i => acc * f i) 1 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, one_mul]
    rw [foldl_mul_comm_eq]
    have hca : Commute (f a) (as.foldl (fun acc i => acc * f i) 1) :=
      foldl_commute_of_commute f as (f a) fun i hi =>
        hcomm a (List.mem_cons_self ..) i (List.mem_cons_of_mem a hi)
    have hih := ih (fun i hi => hidemp i (List.mem_cons_of_mem a hi))
      (fun i hi j hj => hcomm i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj))
    calc
      (f a * as.foldl (fun acc i => acc * f i) 1) * (f a * as.foldl (fun acc i => acc * f i) 1)
        = f a * (as.foldl (fun acc i => acc * f i) 1 * f a) *
            as.foldl (fun acc i => acc * f i) 1 := by simp [mul_assoc]
      _ = (f a * f a) *
            (as.foldl (fun acc i => acc * f i) 1 * as.foldl (fun acc i => acc * f i) 1) := by
          rw [← hca.eq]; simp [mul_assoc]
      _ = f a * as.foldl (fun acc i => acc * f i) 1 := by
          rw [hidemp a (List.mem_cons_self ..), hih]

theorem stabilizerProjector_mul_self {n m : ℕ} (P : Fin m → SignedPauli n)
    (hcomm : ∀ i j : Fin m, Commute (P i).matrix (P j).matrix) :
    stabilizerProjector P * stabilizerProjector P = stabilizerProjector P :=
  foldl_mul_self_of_idemp_comm (fun k => singleStabilizerProjector (P k)) _
    (fun k _ => singleStabilizerProjector_mul_self (P k))
    (fun i _ j _ => commute_singleStabilizerProjector (hcomm i j))

/-- Exact imaginary-time exponential for commuting Pauli terms:
$\exp(t(-H_p - (\sum_k \lambda_k) I)) = \prod_{k=0}^{m-1} (\Pi_k + e^{-2 t \lambda_k}(I - \Pi_k))$.
-/
theorem exp_commuting_pauli_eq_prod {n m : ℕ} (lam : Fin m → ℝ) (P : Fin m → SignedPauli n)
    (hcomm : ∀ i j : Fin m, Commute (P i).matrix (P j).matrix) (t : ℝ) :
    NormedSpace.exp
        (t • (-pqcPauliHamiltonian lam P - ((∑ k : Fin m, lam k : ℝ) : ℂ) •
          (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))) =
      (List.finRange m).foldl
        (fun acc k => acc * (singleStabilizerProjector (P k) +
          (Real.exp (-2 * t * lam k) : ℂ) • (1 - singleStabilizerProjector (P k)))) 1 := by
  let A : Fin m → Matrix (Fin n → Bool) (Fin n → Bool) ℂ := fun k =>
    ((-2 * t * lam k : ℝ) : ℂ) • (1 - singleStabilizerProjector (P k))
  have hsingle (k : Fin m) :
      NormedSpace.exp (A k) =
        singleStabilizerProjector (P k) +
          (Real.exp (-2 * t * lam k) : ℂ) • (1 - singleStabilizerProjector (P k)) := by
    let Q := (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - singleStabilizerProjector (P k)
    have hQ2 : Q * Q = Q := by
      simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        singleStabilizerProjector_mul_self]
      abel
    have hQpow : ∀ r : ℕ, 1 ≤ r → Q ^ r = Q := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero => simp
        | succ r => rw [pow_succ, ih (by omega), hQ2]
    let c : ℝ := -2 * t * lam k
    have hA_eq : A k = c • Q := by
      ext _ _; simp [A, Q, c, Complex.real_smul]
    have hsum_exp := matrix_expSeries_hasSum (c • Q)
    have hsum_target :
        HasSum (fun r : ℕ => ((r.factorial : ℝ)⁻¹ : ℝ) • (c • Q) ^ r)
          ((1 - Q) + (Real.exp c : ℝ) • Q) := by
      have hreal : HasSum (fun r : ℕ => c ^ r / (r.factorial : ℝ)) (Real.exp c) := by
        simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp c
      have hsub : HasSum (fun r : ℕ => if r = 0 then (0 : ℝ) else c ^ r / (r.factorial : ℝ))
          (Real.exp c - 1) := by
        have h0 := hreal.sub (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
        refine h0.congr_fun fun r => ?_
        cases r <;> simp
      have hQsum :
          HasSum (fun r : ℕ => (if r = 0 then (0 : ℝ) else c ^ r / (r.factorial : ℝ)) • Q)
            ((Real.exp c - 1) • Q) :=
        hsub.smul_const Q
      have h0sum :
          HasSum (fun r : ℕ => if r = 0 then (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) else 0)
            (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
        hasSum_ite_eq 0 (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
      have htot := h0sum.add hQsum
      have hrhs : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) + (Real.exp c - 1) • Q =
          (1 - Q) + (Real.exp c : ℝ) • Q := by
        rw [sub_smul, one_smul]; abel
      rw [hrhs] at htot
      refine htot.congr_fun fun r => ?_
      cases r with
      | zero => simp
      | succ r =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, smul_pow, hQpow (r + 1) (by omega),
          smul_smul, div_eq_inv_mul]
    rw [hA_eq, hsum_exp.unique hsum_target]
    ext y x
    simp only [Q, c, sub_sub_cancel, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      smul_eq_mul]
  have hsum_eq :
      t • (-pqcPauliHamiltonian lam P - ((∑ k : Fin m, lam k : ℝ) : ℂ) •
          (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
        ∑ k : Fin m, A k := by
    ext y x
    rw [pqcPauliHamiltonian_eq_sum]
    simp only [A, singleStabilizerProjector, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.sum_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  have hA_comm (i j : Fin m) : Commute (A i) (A j) := by
    have hP : Commute (singleStabilizerProjector (P i)) (singleStabilizerProjector (P j)) :=
      commute_singleStabilizerProjector (hcomm i j)
    have hQ : Commute (1 - singleStabilizerProjector (P i))
        (1 - singleStabilizerProjector (P j)) :=
      (Commute.one_left _).sub_left ((Commute.one_right _).sub_right hP)
    exact (hQ.smul_left _).smul_right _
  have hfold_exp : ∀ l : List (Fin m),
      NormedSpace.exp (l.foldl (fun acc k => acc + A k) 0) =
        l.foldl (fun acc k => acc * NormedSpace.exp (A k)) 1 := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp [NormedSpace.exp_zero]
    | append_singleton xs k ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hcm : Commute (xs.foldl (fun acc j => acc + A j) 0) (A k) := by
        clear ih
        have hgen : ∀ (a : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
            Commute a (A k) → Commute (xs.foldl (fun acc j => acc + A j) a) (A k) := by
          induction xs with
          | nil => intro a ha; exact ha
          | cons y ys ihy =>
            intro a ha
            exact ihy (a + A y) (ha.add_left (hA_comm y k))
        exact hgen 0 (Commute.zero_left _)
      rw [Matrix.exp_add_of_commute _ _ hcm, ih]
  have hfin_sum : ∑ k : Fin m, A k = (List.finRange m).foldl (fun acc k => acc + A k) 0 := by
    have huniv : (Finset.univ : Finset (Fin m)) = (List.finRange m).toFinset := by
      ext k; simp
    have h1 : ∑ k : Fin m, A k = ((List.finRange m).map A).sum := by
      rw [huniv, List.sum_toFinset A (List.nodup_finRange m)]
    rw [h1]
    have hfold : ∀ (l : List (Fin m)) (a : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
        l.foldl (fun acc k => acc + A k) a = a + (l.map A).sum := by
      intro l
      induction l with
      | nil => intro a; simp
      | cons x xs ih =>
        intro a
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]
    simpa using (hfold (List.finRange m) 0).symm
  rw [hsum_eq, hfin_sum, hfold_exp]
  congr 1
  funext acc k
  rw [hsingle k]

/-- **Frustration-free ground-state preparation** (`main.tex:205`):
when the Pauli terms $P_k$ commute pairwise and $\lambda_k > 0$, the PQC-encoded state
$\mathcal{PQC}[(\rho_{S,t})_{01}]$ converges as $t \to +\infty$ to the projected ground state
$\Pi_g \mathcal{PQC}[(\rho_{S,0})_{01}]$. -/
theorem tendsto_pqcMap_frustrationFree {n m : ℕ} (lam : Fin m → ℝ)
    (hlam : ∀ k, 0 < lam k) (P : Fin m → SignedPauli n)
    (hcomm : ∀ i j : Fin m, Commute (P i).matrix (P j).matrix)
    (ρ₀ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ) :
    Tendsto (fun t : ℝ => pqcMap (upperRightBlock (pqcLindbladEvolve lam P t ρ₀)))
      atTop
      (nhds (WithLp.toLp 2 (stabilizerProjector P *ᵥ (pqcMap (upperRightBlock ρ₀)).ofLp))) := by
  have hmat :
      Tendsto
        (fun t : ℝ => (List.finRange m).foldl
          (fun acc k => acc * (singleStabilizerProjector (P k) +
            (Real.exp (-2 * t * lam k) : ℂ) • (1 - singleStabilizerProjector (P k)))) 1)
        atTop (nhds (stabilizerProjector P)) := by
    have hfactor (k : Fin m) :
        Tendsto (fun t : ℝ => singleStabilizerProjector (P k) +
            (Real.exp (-2 * t * lam k) : ℂ) • (1 - singleStabilizerProjector (P k)))
          atTop (nhds (singleStabilizerProjector (P k))) := by
      have hmul : Tendsto (fun t : ℝ => t * (2 * lam k)) atTop atTop :=
        Tendsto.atTop_mul_const (by linarith [hlam k]) tendsto_id
      have hexp : Tendsto (fun t : ℝ => Real.exp (-(t * (2 * lam k)))) atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
      have hexp' : Tendsto (fun t : ℝ => ((Real.exp (-2 * t * lam k) : ℝ) : ℂ)) atTop (nhds 0) := by
        have h1 : (fun t : ℝ => ((Real.exp (-2 * t * lam k) : ℝ) : ℂ)) =
            Complex.ofReal ∘ fun t => Real.exp (-(t * (2 * lam k))) := by
          funext t; simp only [Function.comp_def]; congr 2; ring
        rw [h1, show (0 : ℂ) = Complex.ofReal 0 from rfl]
        exact (Complex.continuous_ofReal.tendsto 0).comp hexp
      have hsmul := hexp'.smul (tendsto_const_nhds (x := 1 - singleStabilizerProjector (P k)))
      simpa using (tendsto_const_nhds (x := singleStabilizerProjector (P k))).add hsmul
    have hfold : ∀ (l : List (Fin m)) (F : ℝ → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
        Tendsto F atTop (nhds M) →
        Tendsto (fun t => l.foldl (fun acc k => acc * (singleStabilizerProjector (P k) +
            (Real.exp (-2 * t * lam k) : ℂ) • (1 - singleStabilizerProjector (P k)))) (F t))
          atTop (nhds (l.foldl (fun acc k => acc * singleStabilizerProjector (P k)) M)) := by
      intro l
      induction l with
      | nil => intro F M hF; exact hF
      | cons k ks ih =>
        intro F M hF
        exact ih _ _ (hF.mul (hfactor k))
    exact hfold (List.finRange m) (fun _ => 1) 1 tendsto_const_nhds
  have hvec :
      Tendsto (fun t : ℝ =>
        WithLp.toLp 2 (NormedSpace.exp (t • (-pqcPauliHamiltonian lam P -
            ((∑ k : Fin m, lam k : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) _ ℂ))) *ᵥ
          (pqcMap (upperRightBlock ρ₀)).ofLp))
        atTop (nhds (WithLp.toLp 2 (stabilizerProjector P *ᵥ
          (pqcMap (upperRightBlock ρ₀)).ofLp))) := by
    simp_rw [exp_commuting_pauli_eq_prod lam P hcomm]
    have hcont :
        Continuous (fun M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ =>
          WithLp.toLp 2 (M *ᵥ (pqcMap (upperRightBlock ρ₀)).ofLp)) := by
      have hc1 : Continuous (fun M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ =>
          M *ᵥ (pqcMap (upperRightBlock ρ₀)).ofLp) := by
        rw [continuous_pi_iff]
        intro b
        change Continuous fun M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ =>
          ∑ x : Fin n → Bool, M b x * (pqcMap (upperRightBlock ρ₀)).ofLp x
        fun_prop
      exact (EuclideanSpace.equiv (Fin n → Bool) ℂ).symm.continuous.comp hc1
    exact (hcont.tendsto _).comp hmat
  simpa only [pqcMap_pqcLindbladEvolve] using hvec

/-- Product of selected stabilizer generators $\prod_{k : c_k = 1} (-P_k)$ for
`c : Fin m → Bool`. -/
noncomputable def stabilizerGroupElem {n m : ℕ} (P : Fin m → SignedPauli n)
    (c : Fin m → Bool) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (List.finRange m).foldl
    (fun acc k => acc * if c k then -(P k).matrix else 1) 1

theorem stabilizerGroupElem_single {n : ℕ} (P : Fin 1 → SignedPauli n) (c : Fin 1 → Bool) :
    stabilizerGroupElem P c = if c 0 then -(P 0).matrix else 1 := by
  simp [stabilizerGroupElem, List.finRange]

/-- Expansion $\Pi_g = 2^{-m} \sum_{c \in \{0,1\}^m} \prod_k (-P_k)^{c_k}$. -/
theorem stabilizerProjector_eq_avg_group {n m : ℕ} (P : Fin m → SignedPauli n) :
    stabilizerProjector P =
      (((2 : ℂ) ^ m)⁻¹) • ∑ c : Fin m → Bool, stabilizerGroupElem P c := by
  have hlist : ∀ (l : List (Fin m)), l.Nodup →
      l.foldl (fun acc k => acc * singleStabilizerProjector (P k)) 1 =
        (((2 : ℂ) ^ l.length)⁻¹) •
          ∑ c ∈ (Finset.univ : Finset (Fin m → Bool)).filter (fun c => ∀ k, k ∉ l → c k = false),
            l.foldl (fun acc k => acc * if c k then -(P k).matrix else 1) 1 := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      simp only [List.foldl_nil, List.length_nil, pow_zero, inv_one, one_smul]
      rw [Finset.sum_eq_single (0 : Fin m → Bool) (fun c hc hne => by
        exfalso
        apply hne
        funext k
        exact (Finset.mem_filter.mp hc).2 k (by simp)) (by simp)]
    | append_singleton xs k ih =>
      intro hnd
      have hnd_xs : xs.Nodup := (List.nodup_append.mp hnd).1
      have hk_not : k ∉ xs := by
        intro hmem
        exact (List.nodup_append.mp hnd).2.2 k hmem k (List.mem_singleton_self k) rfl
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hnd_xs, List.length_append,
        List.length_singleton, pow_succ, mul_inv]
      rw [singleStabilizerProjector, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.mul_sub, Matrix.mul_one, Finset.sum_mul, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      let Sfull := (Finset.univ : Finset (Fin m → Bool)).filter
        (fun c => ∀ j, j ∉ xs ++ [k] → c j = false)
      let S0 := Sfull.filter (fun c => c k = false)
      let S1 := Sfull.filter (fun c => c k = true)
      have hsplit : ∑ c ∈ Sfull,
            (xs ++ [k]).foldl (fun acc j => acc * if c j then -(P j).matrix else 1) 1 =
          (∑ c ∈ S0,
              (xs ++ [k]).foldl (fun acc j => acc * if c j then -(P j).matrix else 1) 1) +
          (∑ c ∈ S1,
              (xs ++ [k]).foldl (fun acc j => acc * if c j then -(P j).matrix else 1) 1) := by
        rw [← Finset.sum_filter_add_sum_filter_not Sfull (fun c => c k = false)]
        congr 1
        refine Finset.sum_congr (by ext c; simp [S1]) fun _ _ => rfl
      rw [hsplit]
      congr 1
      · refine Finset.sum_bij (fun c _ => c)
          (fun c hc => by
            have h1 := (Finset.mem_filter.mp hc).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj =>
              h1 j fun hxj => hj (List.mem_append_left _ hxj)⟩, h1 k hk_not⟩)
          (fun _ _ _ _ h => h)
          (fun c hc => by
            obtain ⟨hc1, hck⟩ := Finset.mem_filter.mp hc
            refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, rfl⟩
            by_cases hjk : j = k
            · subst hjk; exact hck
            · exact (Finset.mem_filter.mp hc1).2 j (by simp [hj, hjk]))
          (fun c hc => by
            have hck : c k = false := (Finset.mem_filter.mp hc).2 k hk_not
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hck]
            simp)
      · refine Finset.sum_bij (fun c _ => Function.update c k true)
          (fun c hc => by
            have h1 := (Finset.mem_filter.mp hc).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩,
              by simp⟩
            have hjk : j ≠ k := fun h => hj (by simp [h])
            rw [Function.update_of_ne hjk]
            exact h1 j fun hxj => hj (List.mem_append_left _ hxj))
          (fun c₁ hc₁ c₂ hc₂ h => by
            funext j
            by_cases hjk : j = k
            · rw [hjk]
              rw [(Finset.mem_filter.mp hc₁).2 k hk_not, (Finset.mem_filter.mp hc₂).2 k hk_not]
            · have := congrFun h j
              simpa [Function.update_of_ne hjk] using this)
          (fun c hc => by
            obtain ⟨hc1, hck⟩ := Finset.mem_filter.mp hc
            refine ⟨Function.update c k false,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, ?_⟩
            · by_cases hjk : j = k
              · subst hjk; simp
              · rw [Function.update_of_ne hjk]
                exact (Finset.mem_filter.mp hc1).2 j (by simp [hj, hjk])
            · funext j
              by_cases hjk : j = k
              · subst hjk; simp [hck]
              · simp [Function.update_of_ne hjk])
          (fun c _ => by
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Function.update_self]
            simp only [↓reduceIte, Matrix.mul_neg]
            congr 1
            have hsame : ∀ (ys : List (Fin m)) (a : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
                k ∉ ys →
                ys.foldl (fun acc j => acc * if c j then -(P j).matrix else 1) a =
                ys.foldl (fun acc j =>
                  acc * if Function.update c k true j then -(P j).matrix else 1) a := by
              intro ys
              induction ys with
              | nil => intro a _; rfl
              | cons y ys ihy =>
                intro a hky
                have hyk : y ≠ k := fun h => hky (h ▸ List.mem_cons_self ..)
                simp only [List.foldl_cons, Function.update_of_ne hyk]
                exact ihy _ fun h => hky (List.mem_cons_of_mem y h)
            rw [hsame xs 1 hk_not])
  have hres := hlist (List.finRange m) (List.nodup_finRange m)
  rw [List.length_finRange] at hres
  have hfilt : (Finset.univ : Finset (Fin m → Bool)).filter
      (fun c => ∀ k, k ∉ List.finRange m → c k = false) = Finset.univ := by
    ext c; simp
  rw [hfilt] at hres
  exact hres

/-- Trace of the stabilizer projector equals $2^{n-m}$ when $m \le n$ and all nontrivial products
of stabilizer generators are traceless (`main.tex:205`). -/
theorem stabilizerProjector_trace {n m : ℕ} (P : Fin m → SignedPauli n)
    (hindep : ∀ c : Fin m → Bool, c ≠ 0 → (stabilizerGroupElem P c).trace = 0) :
    (stabilizerProjector P).trace = (2 : ℂ) ^ n / (2 : ℂ) ^ m := by
  rw [stabilizerProjector_eq_avg_group, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
    Finset.sum_eq_single (0 : Fin m → Bool) (fun c _ hc => hindep c hc) (by simp)]
  have h0 : stabilizerGroupElem P 0 = 1 := by
    have hfold : ∀ l : List (Fin m),
        l.foldl (fun acc k => acc * if (0 : Fin m → Bool) k then -(P k).matrix else 1) 1 = 1 := by
      intro l
      induction l with
      | nil => rfl
      | cons k ks ih =>
        have hfk : (0 : Fin m → Bool) k = false := rfl
        simp only [List.foldl_cons, hfk, Bool.false_eq_true, ↓reduceIte, Matrix.one_mul]
        exact ih
    exact hfold (List.finRange m)
  rw [h0, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  ring

/-- Trace of an idempotent matrix equals the dimension of its range. -/
theorem trace_eq_finrank_range_of_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q * Q = Q) :
    Q.trace = (Module.finrank ℂ (LinearMap.range (Matrix.toLin' Q)) : ℂ) := by
  let f : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := Matrix.toLin' Q
  have hf2 : ∀ v, f (f v) = f v := fun v => by
    change Q *ᵥ (Q *ᵥ v) = Q *ᵥ v
    rw [mulVec_mulVec, hQ]
  have hcompl : IsCompl (LinearMap.range f) (LinearMap.ker f) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [Submodule.eq_bot_iff]
      intro v ⟨⟨w, hw⟩, hker⟩
      have hker' : f v = 0 := LinearMap.mem_ker.mp hker
      rw [← hw, ← hf2 w, hw, hker']
    · rw [Submodule.eq_top_iff']
      intro v
      have hdecomp : v = f v + (v - f v) := by abel
      rw [hdecomp]
      refine Submodule.add_mem_sup ⟨v, rfl⟩ ?_
      rw [LinearMap.mem_ker, map_sub, hf2, sub_self]
  let bR := Module.finBasis ℂ (LinearMap.range f)
  let bK := Module.finBasis ℂ (LinearMap.ker f)
  let e := Submodule.prodEquivOfIsCompl (LinearMap.range f) (LinearMap.ker f) hcompl
  let b : Module.Basis (Fin (Module.finrank ℂ (LinearMap.range f)) ⊕
      Fin (Module.finrank ℂ (LinearMap.ker f))) ℂ (ι → ℂ) :=
    (bR.prod bK).map e
  have htr1 : Q.trace = LinearMap.trace ℂ (ι → ℂ) f := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι) f]
    congr 1
    exact (LinearMap.toMatrix'_toLin' Q).symm
  rw [htr1, LinearMap.trace_eq_matrix_trace ℂ b f]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
  have hR (i : Fin (Module.finrank ℂ (LinearMap.range f))) :
      LinearMap.toMatrix b b f (Sum.inl i) (Sum.inl i) = 1 := by
    rw [LinearMap.toMatrix_apply]
    have hmem : b (Sum.inl i) ∈ LinearMap.range f := by
      rw [show b (Sum.inl i) = (bR i : ι → ℂ) by simp [b, e]]
      exact (bR i).2
    obtain ⟨w, hw⟩ := hmem
    have hfix : f (b (Sum.inl i)) = b (Sum.inl i) := by rw [← hw, hf2]
    rw [hfix, b.repr_self, Finsupp.single_eq_same]
  have hK (j : Fin (Module.finrank ℂ (LinearMap.ker f))) :
      LinearMap.toMatrix b b f (Sum.inr j) (Sum.inr j) = 0 := by
    rw [LinearMap.toMatrix_apply]
    have hmem : b (Sum.inr j) ∈ LinearMap.ker f := by
      rw [show b (Sum.inr j) = (bK j : ι → ℂ) by simp [b, e]]
      exact (bK j).2
    rw [LinearMap.mem_ker] at hmem
    rw [hmem, map_zero, Finsupp.zero_apply]
  simp [hR, hK, f]

/-- **Ground-subspace dimension of a stabilizer Hamiltonian** (`main.tex:205`):
for $m \le n$ independent commuting stabilizer generators $-P_1, \dots, -P_m$, the ground
subspace $\mathrm{range}(\Pi_g)$ has complex dimension $2^{n-m}$. -/
theorem finrank_stabilizerGroundSubspace {n m : ℕ} (hmn : m ≤ n)
    (P : Fin m → SignedPauli n)
    (hcomm : ∀ i j : Fin m, Commute (P i).matrix (P j).matrix)
    (hindep : ∀ c : Fin m → Bool, c ≠ 0 → (stabilizerGroupElem P c).trace = 0) :
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' (stabilizerProjector P))) = 2 ^ (n - m) := by
  have htr := stabilizerProjector_trace P hindep
  have hfr := trace_eq_finrank_range_of_idempotent (stabilizerProjector_mul_self P hcomm)
  have hpow : (2 : ℂ) ^ n / (2 : ℂ) ^ m = ((2 ^ (n - m) : ℕ) : ℂ) := by
    have hne : ((2 : ℂ) ^ m) ≠ 0 := by positivity
    rw [div_eq_iff hne]
    push_cast
    rw [← pow_add, Nat.sub_add_cancel hmn]
  rw [hpow] at htr
  exact Nat.cast_injective (hfr.symm.trans htr)

/-! ### Density matrix stabilizer coherence (`main.tex:205`) -/

/-- Hermitianized coherence observable
$M_O = |0\rangle\langle 1| \otimes O + |1\rangle\langle 0| \otimes O^\dagger$ on
`Bool × (Fin n → Bool)`. When $O = O^\dagger$, this coincides with $X \otimes O$. -/
noncomputable def coherenceObservable {n : ℕ} (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ :=
  fun p q =>
    match p.1, q.1 with
    | false, true => O p.2 q.2
    | true, false => Oᴴ p.2 q.2
    | _, _ => 0

theorem coherenceObservable_isHermitian {n : ℕ}
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (coherenceObservable O).IsHermitian := by
  ext ⟨a, y⟩ ⟨b, z⟩
  cases a <;> cases b <;>
    simp [coherenceObservable, conjTranspose_apply]

theorem coherenceObservable_eq_pauliX_kronecker {n : ℕ}
    {O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hO : O.IsHermitian) :
    coherenceObservable O = pauliX ⊗ₖ O := by
  ext ⟨a, y⟩ ⟨b, z⟩
  cases a <;> cases b <;>
    simp only [coherenceObservable, kroneckerMap_apply, pauliX_apply, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, one_mul, zero_mul]
  exact congrFun (congrFun hO.eq y) z

/-- Steady-state coherence identity (`main.tex:205`): if $|\psi_O\rangle$ lies in the ground
subspace ($\forall k,\; (-P_k)|\psi_O\rangle = |\psi_O\rangle$) and $O = S(\psi_O)$, then
$\mathrm{Tr}(\mathcal{L}[\rho]\, M_O) = 0$ for every $\rho$, where
$M_O = |0\rangle\langle 1| \otimes O + |1\rangle\langle 0| \otimes O^\dagger$. -/
theorem trace_pqcLindbladian_mul_coherenceObservable {n m : ℕ} (lam : Fin m → ℝ)
    (P : Fin m → SignedPauli n) {ψO : Qubits n}
    (hground : ∀ k : Fin m, (-(P k).matrix) *ᵥ ψO.ofLp = ψO.ofLp)
    (ρ : Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ) :
    (pqcLindbladian lam P ρ * coherenceObservable (pauliEncode ψO)).trace = 0 := by
  have hfix (k : Fin m) :
      (pqcJumpOp (P k))ᴴ * coherenceObservable (pauliEncode ψO) * pqcJumpOp (P k) =
        coherenceObservable (pauliEncode ψO) := by
    have h1 : (P k).neg.leftOp * pauliEncode ψO * (P k).neg.rightOpᴴ = pauliEncode ψO := by
      rw [(P k).neg.leftOp_mul_pauliEncode_mul_rightOp, SignedPauli.matrix_neg, hground k]
    have h2 : (P k).neg.rightOp * (pauliEncode ψO)ᴴ * (P k).neg.leftOpᴴ = (pauliEncode ψO)ᴴ := by
      have := congrArg Matrix.conjTranspose h1
      simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using this
    rw [(pqcJumpOp_isHermitian (P k)).eq, pqcJumpOp_eq_blockDiag]
    ext ⟨a, y⟩ ⟨b, z⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiag_apply]
    cases a <;> cases b
    · simp [coherenceObservable]
    · have := congrFun (congrFun h1 y) z
      rw [(P k).neg.rightOp_isHermitian.eq] at this
      simpa [coherenceObservable, Matrix.mul_apply] using this
    · have := congrFun (congrFun h2 y) z
      rw [(P k).neg.leftOp_isHermitian.eq] at this
      simpa [coherenceObservable, Matrix.mul_apply] using this
    · simp [coherenceObservable]
  rw [pqcLindbladian_eq_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub]
  have hcyc :
      (pqcJumpOp (P k) * ρ * (pqcJumpOp (P k))ᴴ * coherenceObservable (pauliEncode ψO)).trace =
        (ρ * coherenceObservable (pauliEncode ψO)).trace := by
    calc
      (pqcJumpOp (P k) * ρ * (pqcJumpOp (P k))ᴴ * coherenceObservable (pauliEncode ψO)).trace
        = ((pqcJumpOp (P k))ᴴ * coherenceObservable (pauliEncode ψO) *
            (pqcJumpOp (P k) * ρ)).trace := by
          rw [Matrix.mul_assoc (pqcJumpOp (P k) * ρ), Matrix.trace_mul_comm]
      _ = ((pqcJumpOp (P k))ᴴ * coherenceObservable (pauliEncode ψO) * pqcJumpOp (P k) * ρ).trace :=
          by rw [← Matrix.mul_assoc]
      _ = (coherenceObservable (pauliEncode ψO) * ρ).trace := by rw [hfix k]
      _ = (ρ * coherenceObservable (pauliEncode ψO)).trace := Matrix.trace_mul_comm _ _
  rw [hcyc, sub_self, smul_zero]

/-- **Steady density matrix stabilizer coherence** (`main.tex:205`):
for any trajectory $\rho(t)$ solving $\dot{\rho} = \mathcal{L}[\rho]$ and any ground-subspace
state $|\psi_O\rangle$ with $O = S(\psi_O)$,
$\frac{d}{dt}\mathrm{Tr}(\rho(t)\, M_O) = 0$. -/
theorem hasDerivAt_trace_coherenceObservable_eq_zero {n m : ℕ} (lam : Fin m → ℝ)
    (P : Fin m → SignedPauli n) {ψO : Qubits n}
    (hground : ∀ k : Fin m, (-(P k).matrix) *ᵥ ψO.ofLp = ψO.ofLp)
    {ρ : ℝ → Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ} {t : ℝ}
    (hode : ∀ p q, HasDerivAt (fun u => ρ u p q) (pqcLindbladian lam P (ρ t) p q) t) :
    HasDerivAt (fun u : ℝ => (ρ u * coherenceObservable (pauliEncode ψO)).trace) 0 t := by
  have hsum :
      HasDerivAt (fun u : ℝ => (ρ u * coherenceObservable (pauliEncode ψO)).trace)
        ((pqcLindbladian lam P (ρ t) * coherenceObservable (pauliEncode ψO)).trace) t := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => ?_
    exact (hode p q).mul_const _
  rwa [trace_pqcLindbladian_mul_coherenceObservable lam P hground (ρ t)] at hsum

/-- **Steady $X \otimes O$ coherence when $O$ is Hermitian** (`main.tex:205`):
when $|\psi_O\rangle$ lies in the ground subspace and $O = S(\psi_O)$ is Hermitian
(equivalently, $|\psi_O\rangle$ has real computational-basis amplitudes),
$\frac{d}{dt}\mathrm{Tr}(\rho(t)(X \otimes O)) = 0$. -/
theorem hasDerivAt_trace_pauliX_coherence_eq_zero {n m : ℕ} (lam : Fin m → ℝ)
    (P : Fin m → SignedPauli n) {ψO : Qubits n}
    (hground : ∀ k : Fin m, (-(P k).matrix) *ᵥ ψO.ofLp = ψO.ofLp)
    (hHerm : (pauliEncode ψO).IsHermitian)
    {ρ : ℝ → Matrix (Bool × (Fin n → Bool)) (Bool × (Fin n → Bool)) ℂ} {t : ℝ}
    (hode : ∀ p q, HasDerivAt (fun u => ρ u p q) (pqcLindbladian lam P (ρ t) p q) t) :
    HasDerivAt (fun u : ℝ => (ρ u * (pauliX ⊗ₖ pauliEncode ψO)).trace) 0 t := by
  simpa only [coherenceObservable_eq_pauliX_kronecker hHerm] using
    hasDerivAt_trace_coherenceObservable_eq_zero lam P hground hode

/-- **Formalization note (`main.tex:205`)**: Hermiticity of $O = S(\psi_O)$ is necessary for
$X \otimes O$ itself (rather than $|0\rangle\langle 1|\otimes O + |1\rangle\langle 0|\otimes
O^\dagger$) to be steady. For $n = 1$, $H_p = -Y$, $|\psi_O\rangle = \frac{1}{\sqrt{2}}(|0\rangle +
i|1\rangle)$ lies in the ground subspace ($Y|\psi_O\rangle = |\psi_O\rangle$), yet there exists a
valid density matrix $\rho_0$ such that
$\frac{d}{dt}\mathrm{Tr}(\rho_{S,t}(X \otimes S(\psi_O)))\big|_{t=0} \neq 0$. -/
theorem nonHermitian_coherence_not_steady :
    let P : Fin 1 → SignedPauli 1 := fun _ => ⟨true, fun _ => SinglePauli.Y⟩
    let lam : Fin 1 → ℝ := fun _ => 1
    let ψO : Qubits 1 :=
      WithLp.toLp 2 fun x => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if x 0 then Complex.I else 1)
    let O := pauliEncode ψO
    let ρ₀ : Matrix (Bool × (Fin 1 → Bool)) (Bool × (Fin 1 → Bool)) ℂ :=
      (4⁻¹ : ℂ) • (1 + coherenceObservable Oᴴ)
    (-(P 0).matrix) *ᵥ ψO.ofLp = ψO.ofLp ∧
      IsDensityMatrix ρ₀ ∧
      (pqcLindbladian lam P ρ₀ * (pauliX ⊗ₖ O)).trace ≠ 0 := by
  intro P lam ψO O ρ₀
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := fun h => by
    have := congrFun h 0; simp at this
  have hO_eq : O = (2⁻¹ : ℂ) • (1 + Complex.I • pauliX1) := by
    ext y x
    dsimp only [O]
    rw [pauliEncode_apply]
    have hadd : (y + x) 0 = (y 0 ^^ x 0) := rfl
    simp only [ψO, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, pauliX1_apply,
      smul_eq_mul, hadd, pow_one]
    have h1iff : (y = x) ↔ (y 0 = x 0) := by
      constructor
      · intro h; rw [h]
      · intro h; funext i; fin_cases i; exact h
    simp only [h1iff]
    cases hy : y 0 <;> cases hx : x 0 <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_one, add_zero, zero_add,
        mul_zero, ← mul_assoc]
    · rw [h2]
    · rw [h2]
    · rw [h2]
    · rw [h2]
  have hOH_eq : Oᴴ = (2⁻¹ : ℂ) • (1 - Complex.I • pauliX1) := by
    rw [hO_eq, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      pauliX1_isHermitian.eq]
    have hstar : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
    rw [hstar, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_⟩
  · funext y
    rw [neg_mulVec, Pi.neg_apply, mulVec, dotProduct, fin1_sum_eq]
    simp only [P, SignedPauli.matrix_apply, SinglePauli.mat_Y, pauliY_apply, ψO, Fin.prod_univ_one,
      ↓reduceIte]
    cases hy : y 0
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      ring_nf; simp only [Complex.I_sq]; ring
    · simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, mul_one]
      ring
  · refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
        (coherenceObservable_isHermitian Oᴴ).eq]
      have hstar4 : star (4⁻¹ : ℂ) = (4⁻¹ : ℂ) := by norm_num
      rw [hstar4]
    · intro v
      have hquad :
          star v ⬝ᵥ (ρ₀ *ᵥ v) =
            (4⁻¹ : ℂ) * (∑ x : Fin 1 → Bool,
              (star (v (false, x)) * v (false, x) + star (v (true, x)) * v (true, x))) +
            (8⁻¹ : ℂ) * ((star (v (false, fun _ => false)) * (v (true, fun _ => false) -
                Complex.I * v (true, fun _ => true)) +
              star (v (false, fun _ => true)) * (v (true, fun _ => true) -
                Complex.I * v (true, fun _ => false))) +
              (star (v (true, fun _ => false)) * (v (false, fun _ => false) +
                Complex.I * v (false, fun _ => true)) +
              star (v (true, fun _ => true)) * (v (false, fun _ => true) +
                Complex.I * v (false, fun _ => false)))) := by
        simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fintype.sum_bool, fin1_sum_eq,
          ρ₀, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, coherenceObservable,
          conjTranspose_apply, hO_eq, pauliX1_apply, smul_eq_mul,
          Prod.mk.injEq, hne, Ne.symm hne, ↓reduceIte, true_and, and_self,
          star_mul', star_add, Complex.star_def, Complex.conj_I, map_inv₀, map_ofNat]
        norm_num
        ring
      let a0 := v (false, fun _ => false)
      let a1 := v (false, fun _ => true)
      let b0 := v (true, fun _ => false)
      let b1 := v (true, fun _ => true)
      have hsos :
          star v ⬝ᵥ (ρ₀ *ᵥ v) =
            (8⁻¹ : ℂ) * (star (a0 + b0) * (a0 + b0) + star (a1 + b1) * (a1 + b1) +
              star (a0 - Complex.I * b1) * (a0 - Complex.I * b1) +
              star (a1 - Complex.I * b0) * (a1 - Complex.I * b0)) := by
        rw [hquad, fin1_sum_eq]
        simp only [a0, a1, b0, b1, star_add, star_sub, star_mul', Complex.star_def,
          Complex.conj_I]
        ring_nf
        simp only [Complex.I_sq]
        ring
      rw [hsos]
      have hterm (z : ℂ) : (0 : ℂ) ≤ star z * z := by
        rw [Complex.star_def, Complex.conj_mul']
        exact_mod_cast sq_nonneg ‖z‖
      have hsum_nn : (0 : ℂ) ≤
          star (a0 + b0) * (a0 + b0) + star (a1 + b1) * (a1 + b1) +
            star (a0 - Complex.I * b1) * (a0 - Complex.I * b1) +
            star (a1 - Complex.I * b0) * (a1 - Complex.I * b0) :=
        add_nonneg (add_nonneg (add_nonneg (hterm _) (hterm _)) (hterm _)) (hterm _)
      have h8 : (0 : ℂ) ≤ (8⁻¹ : ℂ) := by rw [Complex.le_def]; norm_num
      exact mul_nonneg h8 hsum_nn
    · simp only [ρ₀, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fintype.sum_bool,
        fin1_sum_eq, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, coherenceObservable,
        smul_eq_mul]
      norm_num
  · rw [pqcLindbladian_eq_sum]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, lam,
      Complex.ofReal_one, one_smul, pqcJumpOp_eq_blockDiag, P]
    set L := (SignedPauli.mk true (fun _ : Fin 1 => SinglePauli.Y)).neg.leftOp
    set R := (SignedPauli.mk true (fun _ : Fin 1 => SinglePauli.Y)).neg.rightOp
    have hL_eq : L = pauliZ1 := by
      ext y x
      simp only [L, SignedPauli.leftOp_apply, SignedPauli.neg_sign, SignedPauli.neg_ops,
        SinglePauli.leftMat_Y, Fin.prod_univ_one, pauliZ1_apply, pauliZ_apply, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, one_mul]
    have hR_eq : R = -pauliY1 := by
      ext y x
      simp only [R, SignedPauli.rightOp_apply, SignedPauli.neg_ops, SinglePauli.rightMat_Y,
        Fin.prod_univ_one, Matrix.neg_apply, pauliY1_apply, pauliY_apply]
    have htr_block (M : Matrix (Bool × (Fin 1 → Bool)) (Bool × (Fin 1 → Bool)) ℂ) :
        (M * (pauliX ⊗ₖ O)).trace =
          (upperRightBlock M * O).trace + (lowerLeftBlock M * O).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fintype.sum_bool, kroneckerMap_apply, pauliX_apply, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_mul, one_mul, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add, upperRightBlock_apply, lowerLeftBlock_apply]
      ring
    have hUR : upperRightBlock (blockDiag L R * ρ₀ * (blockDiag L R)ᴴ - ρ₀) =
        (4⁻¹ : ℂ) • (L * Oᴴ * Rᴴ - Oᴴ) := by
      ext y z
      simp only [upperRightBlock_apply, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fintype.sum_bool, blockDiag_apply, conjTranspose_apply, ρ₀, Matrix.smul_apply,
        Matrix.add_apply, Matrix.one_apply, coherenceObservable, Prod.mk.injEq,
        Bool.false_eq_true, Bool.true_eq_false, false_and, ↓reduceIte, zero_mul, mul_zero,
        star_zero, Finset.sum_const_zero, add_zero, zero_add, smul_eq_mul]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hLL : lowerLeftBlock (blockDiag L R * ρ₀ * (blockDiag L R)ᴴ - ρ₀) =
        (4⁻¹ : ℂ) • (R * O * Lᴴ - O) := by
      ext y z
      simp only [lowerLeftBlock_apply, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Fintype.sum_bool, blockDiag_apply, conjTranspose_apply, ρ₀, Matrix.smul_apply,
        Matrix.add_apply, Matrix.one_apply, coherenceObservable, Prod.mk.injEq,
        Bool.false_eq_true, Bool.true_eq_false, false_and, ↓reduceIte, zero_mul, mul_zero,
        star_zero, star_star, Finset.sum_const_zero, add_zero, zero_add, smul_eq_mul]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hL_O_R : L * Oᴴ * Rᴴ = -Oᴴ := by
      rw [hL_eq, hR_eq]
      ext y z
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.neg_apply, fin1_sum_eq,
        hOH_eq, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, pauliX1_apply,
        pauliY1_apply, pauliZ1_apply, smul_eq_mul, Complex.star_def, map_neg]
      have h1iff (u v : Fin 1 → Bool) : (u = v) ↔ (u 0 = v 0) :=
        ⟨fun h => by rw [h], fun h => funext fun i => by fin_cases i; exact h⟩
      simp only [h1iff]
      cases hy : y 0 <;> cases hz : z 0
      · simp only [↓reduceIte, Bool.false_eq_true, Bool.not_false, mul_zero, sub_zero, mul_one,
          one_mul, Bool.true_eq_false, zero_sub, mul_neg, zero_mul, neg_zero, add_zero, map_zero,
          Bool.not_true, map_neg, Complex.conj_I, neg_neg, neg_mul, zero_add]
        ring_nf; norm_num [Complex.I_sq]
      · simp only [↓reduceIte, Bool.false_eq_true, Bool.not_false, mul_zero, sub_zero, mul_one,
          one_mul, Bool.true_eq_false, zero_sub, mul_neg, zero_mul, neg_zero, add_zero, map_zero,
          Bool.not_true, Complex.conj_I, neg_neg]
      · simp only [Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.false_eq_true, mul_zero,
          sub_zero, mul_one, zero_mul, zero_sub, mul_neg, neg_mul, one_mul, neg_neg, zero_add,
          Bool.not_true, neg_zero, map_zero, map_neg, Complex.conj_I]
      · simp only [Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.false_eq_true, mul_zero,
          sub_zero, mul_one, zero_mul, zero_sub, mul_neg, neg_mul, one_mul, neg_neg, zero_add,
          Complex.conj_I, Bool.not_true, neg_zero, map_zero, add_zero]
        ring_nf; norm_num [Complex.I_sq]
    have hR_O_L : R * O * Lᴴ = -O := by
      rw [hL_eq, hR_eq]
      ext y z
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.neg_apply, fin1_sum_eq,
        hO_eq, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, pauliX1_apply,
        pauliY1_apply, pauliZ1_apply, smul_eq_mul, Complex.star_def]
      have h1iff (u v : Fin 1 → Bool) : (u = v) ↔ (u 0 = v 0) :=
        ⟨fun h => by rw [h], fun h => funext fun i => by fin_cases i; exact h⟩
      simp only [h1iff]
      cases hy : y 0 <;> cases hz : z 0
      · simp only [↓reduceIte, neg_zero, Bool.not_false, Bool.false_eq_true, mul_zero, add_zero,
          mul_one, zero_mul, neg_neg, Bool.true_eq_false, zero_add, map_one, Bool.not_true,
          map_zero]
        ring_nf; norm_num [Complex.I_sq]
      · simp only [↓reduceIte, neg_zero, Bool.not_false, Bool.false_eq_true, mul_zero, add_zero,
          mul_one, zero_mul, neg_neg, Bool.true_eq_false, zero_add, map_zero, Bool.not_true,
          map_neg, map_one, mul_neg]
        ring
      · simp only [Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.false_eq_true, mul_zero,
          add_zero, mul_one, neg_mul, neg_zero, zero_add, zero_mul, map_one, Bool.not_true,
          map_zero]
        ring
      · simp only [Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.false_eq_true, mul_zero,
          add_zero, mul_one, neg_mul, neg_zero, zero_add, zero_mul, map_zero, Bool.not_true,
          map_neg, map_one, mul_neg, neg_neg]
        ring_nf; norm_num [Complex.I_sq]
    rw [htr_block, hUR, hLL, hL_O_R, hR_O_L]
    have htr_val :
        (((4⁻¹ : ℂ) • (-Oᴴ - Oᴴ)) * O).trace + (((4⁻¹ : ℂ) • (-O - O)) * O).trace = -(2⁻¹ : ℂ) := by
      rw [hOH_eq, hO_eq]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.neg_apply, fin1_sum_eq, Matrix.add_apply,
        Matrix.one_apply, pauliX1_apply, smul_eq_mul, hne, Ne.symm hne, ↓reduceIte]
      ring_nf
      norm_num
    rw [htr_val]
    norm_num

end Papers.arxiv_2412_03109
