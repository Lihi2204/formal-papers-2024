module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Garazi Muguruza, Florian Speelman,
   "Port-Based State Preparation and Applications", arXiv:2402.18356,
   https://arxiv.org/abs/2402.18356, DOI: https://doi.org/10.22331/q-2024-12-18-1573. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Papers.arxiv_2402_18356.Channel

import Cslib.Probability.PMF
import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
import CslibFrontier.Foundations.Quantum.POVM.Mixture
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform

/-!
# Quantum Random Access Codes and Nayak's Bound

Formalization of Section 2.2 of Garazi Muguruza and Florian Speelman,
*Port-Based State Preparation and Applications* (`arXiv:2402.18356`), proving Nayak's bound
(`thm:nayak`, `main.tex:253-257`) unconditionally under standard Lean axioms via the
classical–quantum mutual-information chain rule and Holevo's theorem in `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2402_18356.QRAC`: an `(n, ι, p)`-quantum random access code encoding `n`
  classical bits into density matrices on `ℂ^ι` with per-bit recovery probability at least `p`.
* `Papers.arxiv_2402_18356.QubitQRAC`: an `(n, m, p)`-QRAC encoding `n` bits into `m` qubits
  (`ℂ^{2^m}`).

## Main results

* `Papers.arxiv_2402_18356.nayak_bound_dim`: any `(n, ι, p)`-QRAC with `p ∈ [1/2, 1]` satisfies
  `n * (1 - h(p)) ≤ log₂ |ι|`.
* `Papers.arxiv_2402_18356.nayak_bound` (`thm:nayak`, `main.tex:253-257`): any `(n, m, p)`-QRAC
  with `p ∈ [1/2, 1]` satisfies `n * (1 - h(p)) ≤ m`.
* `Papers.arxiv_2402_18356.nayak_bound_counterexample_below_half`: witness that the bound fails
  for `p < 1/2` (e.g., `n = 2`, `m = 1`, `p = 0`), justifying the sharp domain hypothesis
  `1/2 ≤ p ≤ 1`.
-/

public section

namespace Papers.arxiv_2402_18356

open Matrix Finset
open Cslib.Quantum
open Cslib.Probability.PMF
open scoped ComplexOrder

/-! ### Definition of Quantum Random Access Codes (Definition 2.4) -/

/-- **Definition 2.4 (QRAC, `main.tex:248-250`)**, generalized to an arbitrary finite-dimensional
quantum register `ℂ^ι`: an encoding of `n` classical bits into density matrices on `ℂ^ι` together
with `n` two-outcome POVMs each recovering bit `i` with probability at least `p`. -/
@[ext]
structure QRAC (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℝ) where
  /-- Encoding map `x ↦ ρ_x` from `n`-bit strings to density matrices on `ℂ^ι`. -/
  encode : (Fin n → Bool) → Matrix ι ι ℂ
  /-- Every codeword `ρ_x` is a valid density matrix. -/
  isDensity : ∀ x, IsDensityMatrix (encode x)
  /-- Decoding two-outcome POVM `(M_i^0, M_i^1)` for each bit position `i ∈ Fin n`. -/
  measure : Fin n → POVM Bool ι
  /-- Worst-case per-bit recovery guarantee `Tr(M_i^{x_i} ρ_x) ≥ p`. -/
  success_ge : ∀ (x : Fin n → Bool) (i : Fin n), p ≤ (measure i).densityProb (encode x) (x i)

/-- An `(n, m, p)`-QRAC encoding `n` classical bits into `m` qubits (`ℂ^{2^m}`). -/
abbrev QubitQRAC (n m : ℕ) (p : ℝ) :=
  QRAC n (Fin m → Bool) p

/-! ### Binary Fano Inequality and Uniform Product Disintegration -/

/-- The Shannon entropy of any `PMF Bool` equals `binaryEntropy (ν b).toReal`. -/
private theorem entropy_pmf_bool (ν : PMF Bool) (b : Bool) :
    entropy ν = binaryEntropy (ν b).toReal := by
  have hsum : (ν b).toReal + (ν (!b)).toReal = 1 := by
    have ht := sum_toReal ν
    rw [Fintype.sum_bool] at ht
    cases b
    · simp only [Bool.not_false]; linarith
    · simp only [Bool.not_true]; linarith
  have hcomp : (ν (!b)).toReal = 1 - (ν b).toReal := by linarith
  rw [entropy_eq_sum, Fintype.sum_bool, binaryEntropy_eq_negMulLog_add_div]
  cases b
  · simp only [Bool.not_false] at hcomp
    rw [hcomp, add_comm]
  · simp only [Bool.not_true] at hcomp
    rw [hcomp]

/-- **Binary Fano inequality**: for a uniform bit `X ~ Unif(Bool)` passed through a binary channel
`q : Bool → PMF Bool` with `Pr[Y = b | X = b] ≥ r` for `r ∈ [1/2, 1]`, the mutual information
satisfies `I(X; Y) ≥ 1 - h(r)`. -/
private theorem one_sub_binaryEntropy_le_mutualInfo_bool (q : Bool → PMF Bool) {r : ℝ}
    (hr_half : (2⁻¹ : ℝ) ≤ r) (hr_one : r ≤ 1)
    (hacc : ∀ b : Bool, r ≤ (q b b).toReal) :
    1 - binaryEntropy r ≤
      mutualInfo ((uniformOfFintype Bool).bind fun b ↦ (q b).map (b, ·)) := by
  let u : PMF Bool := uniformOfFintype Bool
  let joint : PMF (Bool × Bool) := u.bind fun b ↦ (q b).map (b, ·)
  let joint' : PMF (Bool × Bool) := joint.map Prod.swap
  have hfst_joint : joint.map Prod.fst = u := by
    simp only [joint, PMF.map_bind, PMF.map_comp]
    have hconst : (fun b : Bool ↦ (q b).map (Prod.fst ∘ fun y ↦ (b, y))) = fun b ↦ PMF.pure b := by
      funext b
      exact PMF.map_const (q b) b
    rw [hconst, PMF.bind_pure]
  have hsnd_joint' : joint'.map Prod.snd = u := by
    rw [show joint'.map Prod.snd = joint.map Prod.fst by simp [joint', PMF.map_comp]; rfl,
      hfst_joint]
  have hmut_swap : mutualInfo joint = mutualInfo joint' := by
    have hfst' : joint'.map Prod.fst = joint.map Prod.snd := by
      simp [joint', PMF.map_comp]; rfl
    have hent' : entropy joint' = entropy joint :=
      entropy_map_of_injective joint Prod.swap_injective
    have hm1 : mutualInfo joint =
        entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint := by
      have hid : joint.map (fun ab : Bool × Bool ↦ (ab.1, ab.2)) = joint := PMF.map_id joint
      simpa only [hid] using mutualInfo_map joint Prod.fst Prod.snd
    have hm2 : mutualInfo joint' =
        entropy (joint'.map Prod.fst) + entropy (joint'.map Prod.snd) - entropy joint' := by
      have hid : joint'.map (fun ab : Bool × Bool ↦ (ab.1, ab.2)) = joint' := PMF.map_id joint'
      simpa only [hid] using mutualInfo_map joint' Prod.fst Prod.snd
    rw [hm1, hm2, hfst', hsnd_joint', hfst_joint, hent']
    ring
  have hu_ent : entropy u = 1 := by
    rw [show u = uniformOfFintype Bool from rfl, entropy_uniform, Fintype.card_bool,
      Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  rw [show ((uniformOfFintype Bool).bind fun b ↦ (q b).map (b, ·)) = joint from rfl,
    hmut_swap, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, hsnd_joint', hu_ent]
  suffices hcond : conditionalEntropy joint' ≤ binaryEntropy r by linarith
  rw [conditionalEntropy_eq_sum, Fintype.sum_bool]
  let w : Bool → ℝ := fun y ↦ ((joint'.map Prod.fst) y).toReal
  let e : Bool → ℝ := fun y ↦ (conditionalSnd joint' y (!y)).toReal
  have hw_nn (y : Bool) : 0 ≤ w y := ENNReal.toReal_nonneg
  have hw_sum : w true + w false = 1 := by
    have ht := sum_toReal (joint'.map Prod.fst)
    rwa [Fintype.sum_bool] at ht
  have he_mem (y : Bool) : e y ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ (!y))
  have hent_eq (y : Bool) : entropy (conditionalSnd joint' y) = binaryEntropy (e y) :=
    entropy_pmf_bool (conditionalSnd joint' y) (!y)
  rw [hent_eq true, hent_eq false]
  have hjensen : w true * binaryEntropy (e true) + w false * binaryEntropy (e false) ≤
      binaryEntropy (w true * e true + w false * e false) := by
    simpa only [smul_eq_mul] using
      concaveOn_binaryEntropy.2 (he_mem true) (he_mem false) (hw_nn true) (hw_nn false) hw_sum
  have hmul (y : Bool) : w y * e y = (joint (!y, y)).toReal := by
    have hprod : (joint'.map Prod.fst) y * conditionalSnd joint' y (!y) = joint' (y, !y) :=
      marginal_mul_conditionalSnd joint' y (!y)
    have hswap_apply : joint' (y, !y) = joint (!y, y) := by
      have hinj := map_apply_of_injective joint Prod.swap_injective (!y, y)
      simpa [joint', Prod.swap] using hinj
    rw [show w y * e y = ((joint'.map Prod.fst) y * conditionalSnd joint' y (!y)).toReal from
      (ENNReal.toReal_mul).symm, hprod, hswap_apply]
  have hjoint_apply (a b : Bool) : (joint (a, b)).toReal = (2⁻¹ : ℝ) * (q a b).toReal := by
    have hja : joint (a, b) = u a * q a b := by
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
      · congr 1
        exact map_apply_of_injective (q a) (fun _ _ h ↦ (Prod.mk.inj h).2) b
      · intro c _ hc
        have hzero : ((q c).map (c, ·)) (a, b) = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hc]
        rw [hzero, mul_zero]
      · simp
    have hua : (u a).toReal = (2⁻¹ : ℝ) := by
      simp [u, uniformOfFintype_apply]
    rw [hja, ENNReal.toReal_mul, hua]
  have hsum_q (b : Bool) : (q b b).toReal + (q b (!b)).toReal = 1 := by
    have ht := sum_toReal (q b)
    rw [Fintype.sum_bool] at ht
    cases b
    · simp only [Bool.not_false]; linarith
    · simp only [Bool.not_true]; linarith
  have hE_le : w true * e true + w false * e false ≤ 1 - r := by
    rw [hmul true, hmul false, Bool.not_true, Bool.not_false,
      hjoint_apply false true, hjoint_apply true false]
    have hf := hacc false
    have ht := hacc true
    have hsf := hsum_q false
    have hst := hsum_q true
    simp only [Bool.not_false, Bool.not_true] at hsf hst
    linarith
  have hE_nn : 0 ≤ w true * e true + w false * e false := by
    have := mul_nonneg (hw_nn true) (he_mem true).1
    have := mul_nonneg (hw_nn false) (he_mem false).1
    linarith
  have h1mr_mem : 1 - r ∈ Set.Icc (0 : ℝ) (2⁻¹ : ℝ) := ⟨by linarith, by linarith⟩
  have hE_mem : w true * e true + w false * e false ∈ Set.Icc (0 : ℝ) (2⁻¹ : ℝ) :=
    ⟨hE_nn, hE_le.trans h1mr_mem.2⟩
  have hmono : binaryEntropy (w true * e true + w false * e false) ≤ binaryEntropy (1 - r) :=
    binaryEntropy_strictMonoOn.monotoneOn hE_mem h1mr_mem hE_le
  rw [binaryEntropy_one_sub] at hmono
  exact hjensen.trans hmono

/-- Real-valued chain rule for Holevo information on uniform product distributions `X × Y`. -/
private theorem holevoInformation_uniform_prod {ι X Y : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (ρ : X × Y → Matrix ι ι ℂ) :
    let σ : X → Matrix ι ι ℂ := fun x ↦ ∑ y : Y, (uniformOfFintype Y y).toReal • ρ (x, y)
    holevoInformation (uniformOfFintype (X × Y)) ρ =
      holevoInformation (uniformOfFintype X) σ +
        ∑ x : X, (uniformOfFintype X x).toReal *
          holevoInformation (uniformOfFintype Y) (fun y ↦ ρ (x, y)) := by
  intro σ
  have hwt (x : X) (y : Y) :
      (uniformOfFintype (X × Y) (x, y)).toReal =
        (uniformOfFintype X x).toReal * (uniformOfFintype Y y).toReal := by
    simp only [uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _)),
      ENNReal.toReal_mul]
  have havg : (∑ z : X × Y, (uniformOfFintype (X × Y) z).toReal • ρ z) =
      ∑ x : X, (uniformOfFintype X x).toReal • σ x := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [σ, Finset.smul_sum, smul_smul, hwt]
  have hent : (∑ z : X × Y, (uniformOfFintype (X × Y) z).toReal * vonNeumannEntropy (ρ z)) =
      ∑ x : X, (uniformOfFintype X x).toReal *
        ∑ y : Y, (uniformOfFintype Y y).toReal * vonNeumannEntropy (ρ (x, y)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hwt, mul_assoc]
  simp only [holevoInformation, havg, hent, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Reindexing a uniform ensemble by an equivalence preserves its Holevo information. -/
private theorem holevoInformation_uniform_equiv {ι X Y : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (e : X ≃ Y) (ρ : Y → Matrix ι ι ℂ) :
    holevoInformation (uniformOfFintype Y) ρ =
      holevoInformation (uniformOfFintype X) (ρ ∘ e) := by
  have hwt (x : X) : (uniformOfFintype Y (e x)).toReal = (uniformOfFintype X x).toReal := by
    simp only [uniformOfFintype_apply, Fintype.card_congr e]
  simp only [holevoInformation]
  congr 1
  · congr 1
    exact (Fintype.sum_equiv e _ _ fun x ↦ by rw [hwt]; rfl).symm
  · exact (Fintype.sum_equiv e _ _ fun x ↦ by rw [hwt]; rfl).symm

/-- Inductive lower bound on the uniform-prior Holevo information of a QRAC. -/
private theorem n_mul_one_sub_binaryEntropy_le_holevoInformation
    {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp_half : (2⁻¹ : ℝ) ≤ p) (hp_one : p ≤ 1) :
    ∀ {n : ℕ} (C : QRAC n ι p),
      (n : ℝ) * (1 - binaryEntropy p) ≤
        holevoInformation (uniformOfFintype (Fin n → Bool)) C.encode
  | 0, C => by
    simp only [Nat.cast_zero, zero_mul]
    exact holevoInformation_nonneg _ C.isDensity
  | n + 1, C => by
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) := Fin.consEquiv fun _ ↦ Bool
    rw [holevoInformation_uniform_equiv e C.encode, holevoInformation_uniform_prod (C.encode ∘ e)]
    let σ : Bool → Matrix ι ι ℂ :=
      fun b ↦ ∑ y : Fin n → Bool, (uniformOfFintype (Fin n → Bool) y).toReal • C.encode (e (b, y))
    have hσ (b : Bool) : IsDensityMatrix (σ b) :=
      isDensityMatrix_pmf_sum (uniformOfFintype (Fin n → Bool))
        (fun y ↦ C.encode (e (b, y))) (fun y ↦ C.isDensity (e (b, y)))
    have hhead : 1 - binaryEntropy p ≤ holevoInformation (uniformOfFintype Bool) σ := by
      have hholevo :=
        mutualInfo_measureDensity_le_holevoInformation (uniformOfFintype Bool) hσ (C.measure 0)
      have hfano : 1 - binaryEntropy p ≤
          mutualInfo ((uniformOfFintype Bool).bind fun b ↦
            ((C.measure 0).measureDensity (σ b) (hσ b)).map (b, ·)) := by
        apply one_sub_binaryEntropy_le_mutualInfo_bool
          (fun b ↦ (C.measure 0).measureDensity (σ b) (hσ b)) hp_half hp_one
        intro b
        rw [POVM.measureDensity_apply,
          ENNReal.toReal_ofReal ((C.measure 0).densityProb_nonneg (hσ b).posSemidef b)]
        have hlin : ∀ (s : Finset (Fin n → Bool)) (f : (Fin n → Bool) → Matrix ι ι ℂ),
            (C.measure 0).densityProb (∑ y ∈ s, f y) b =
              ∑ y ∈ s, (C.measure 0).densityProb (f y) b := by
          intro s f
          induction s using Finset.induction_on with
          | empty => simp [POVM.densityProb]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, POVM.densityProb_add, ih]
        dsimp only [σ]
        rw [hlin]
        have hsum_w : ∑ y : Fin n → Bool, (uniformOfFintype (Fin n → Bool) y).toReal = 1 :=
          sum_toReal _
        calc
          p = (∑ y : Fin n → Bool, (uniformOfFintype (Fin n → Bool) y).toReal) * p := by
                rw [hsum_w, one_mul]
          _ = ∑ y : Fin n → Bool, (uniformOfFintype (Fin n → Bool) y).toReal * p :=
                Finset.sum_mul _ _ _
          _ ≤ ∑ y : Fin n → Bool,
                (C.measure 0).densityProb
                  ((uniformOfFintype (Fin n → Bool) y).toReal • C.encode (e (b, y))) b := by
                refine Finset.sum_le_sum fun y _ ↦ ?_
                rw [POVM.densityProb_smul]
                refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                have he0 : e (b, y) 0 = b := by simp [e]
                simpa only [he0] using C.success_ge (e (b, y)) 0
      exact hfano.trans hholevo
    have htail : (n : ℝ) * (1 - binaryEntropy p) ≤
        ∑ b : Bool, ((uniformOfFintype Bool) b).toReal *
          holevoInformation (uniformOfFintype (Fin n → Bool)) (fun y ↦ (C.encode ∘ e) (b, y)) := by
      have hterm (b : Bool) : (n : ℝ) * (1 - binaryEntropy p) ≤
          holevoInformation (uniformOfFintype (Fin n → Bool)) (fun y ↦ (C.encode ∘ e) (b, y)) := by
        let Cb : QRAC n ι p :=
          { encode := fun y ↦ C.encode (e (b, y))
            isDensity := fun y ↦ C.isDensity (e (b, y))
            measure := fun i ↦ C.measure i.succ
            success_ge := fun y i ↦ by
              have hes : e (b, y) i.succ = y i := by simp [e]
              simpa only [hes] using C.success_ge (e (b, y)) i.succ }
        exact n_mul_one_sub_binaryEntropy_le_holevoInformation hp_half hp_one Cb
      have hsum_b : ∑ b : Bool, ((uniformOfFintype Bool) b).toReal = 1 := sum_toReal _
      calc
        (n : ℝ) * (1 - binaryEntropy p)
            = (∑ b : Bool, ((uniformOfFintype Bool) b).toReal) *
                ((n : ℝ) * (1 - binaryEntropy p)) := by rw [hsum_b, one_mul]
        _ = ∑ b : Bool, ((uniformOfFintype Bool) b).toReal *
              ((n : ℝ) * (1 - binaryEntropy p)) := Finset.sum_mul _ _ _
        _ ≤ ∑ b : Bool, ((uniformOfFintype Bool) b).toReal *
              holevoInformation (uniformOfFintype (Fin n → Bool))
                (fun y ↦ (C.encode ∘ e) (b, y)) :=
              Finset.sum_le_sum fun b _ ↦
                mul_le_mul_of_nonneg_left (hterm b) ENNReal.toReal_nonneg
    have hhead' : 1 - binaryEntropy p ≤
        holevoInformation (uniformOfFintype Bool)
          (fun x ↦ ∑ y : Fin n → Bool,
            ((uniformOfFintype (Fin n → Bool)) y).toReal • (C.encode ∘ e) (x, y)) := hhead
    push_cast
    linarith

/-! ### Nayak's Bound (Theorem 2.1) and Sharpness Witness -/

/-- **General dimension-form Nayak's bound**: any `(n, ι, p)`-QRAC with `p ∈ [1/2, 1]` satisfies
`n (1 - h(p)) ≤ log₂ |ι|`. -/
theorem nayak_bound_dim {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp_half : (2⁻¹ : ℝ) ≤ p) (hp_one : p ≤ 1) (C : QRAC n ι p) :
    (n : ℝ) * (1 - binaryEntropy p) ≤ Real.logb 2 (Fintype.card ι) :=
  (n_mul_one_sub_binaryEntropy_le_holevoInformation hp_half hp_one C).trans
    (holevoInformation_le_logb_card (uniformOfFintype (Fin n → Bool)) C.isDensity)

/-- **Theorem 2.1 (Nayak's bound, `thm:nayak`, `main.tex:253-257`)**:
any `(n, m, p)`-QRAC encoding `n` classical bits into `m` qubits with recovery probability
`p ∈ [1/2, 1]` satisfies `m ≥ n (1 - h(p))`. -/
theorem nayak_bound {n m : ℕ} {p : ℝ}
    (hp_half : (2⁻¹ : ℝ) ≤ p) (hp_one : p ≤ 1) (C : QubitQRAC n m p) :
    (n : ℝ) * (1 - binaryEntropy p) ≤ (m : ℝ) := by
  have h := nayak_bound_dim hp_half hp_one C
  have hcard : Real.logb 2 (Fintype.card (Fin m → Bool)) = (m : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rwa [hcard] at h

/-- **Counterexample showing `p ≥ 1/2` is necessary in `thm:nayak` (`main.tex:253-257`)**:
for `n = 2`, `m = 1` qubit, and `p = 0`, a trivial `(2, 1, 0)`-QRAC exists (using the fixed state
`|0⟩⟨0|` and uniform coin-flip POVM `½ I`), yet `m = 1 < 2 = 2 (1 - h(0))`. -/
theorem nayak_bound_counterexample_below_half :
    Nonempty (QubitQRAC 2 1 0) ∧ (1 : ℝ) < (2 : ℝ) * (1 - binaryEntropy 0) := by
  let ι := Fin 1 → Bool
  let ρ₀ : Matrix ι ι ℂ := (UnitVec.ket (fun _ : Fin 1 ↦ false)).pureState
  have hρ₀ : IsDensityMatrix ρ₀ := (UnitVec.ket (fun _ : Fin 1 ↦ false)).isDensityMatrix_pureState
  let halfPOVM : POVM Bool ι :=
    { effect := fun _ ↦ (2⁻¹ : ℝ) • (1 : Matrix ι ι ℂ)
      posSemidef := fun _ ↦ Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      sum_effect := by
        rw [Fintype.sum_bool, ← add_smul]
        norm_num }
  refine ⟨⟨⟨fun _ ↦ ρ₀, fun _ ↦ hρ₀, fun _ ↦ halfPOVM, fun x i ↦ ?_⟩⟩, ?_⟩
  · have hprob : halfPOVM.densityProb ρ₀ (x i) = (2⁻¹ : ℝ) := by
      simp only [POVM.densityProb, halfPOVM, Matrix.smul_mul, Matrix.one_mul, trace_smul,
        hρ₀.trace_eq_one, Complex.real_smul, mul_one, Complex.ofReal_re]
    rw [hprob]
    norm_num
  · simp

end Papers.arxiv_2402_18356
