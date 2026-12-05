module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonseok Choi, Jongmin Kim, Jung Ho Ahn,
   "Cheddar: A Swift Fully Homomorphic Encryption Library Designed for GPU Architectures",
   arXiv:2407.13055, https://arxiv.org/abs/2407.13055, DOI:
   https://doi.org/10.1145/3760250.3762223. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Algebra.Negacyclic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2407_13055.CkksRns
public import Papers.arxiv_2407_13055.NttAutomorphism
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Operational Sequence Optimizations: Rational Rescaling, Kernel Fusion, and Merged Bootstrapping

This module formalizes the algebraic correctness of Cheddar's operational sequence optimizations
from Sections 5.1--5.2 (Eq. (5), `Seq.2`, `Seq.3`, `Par.4`) and the real-ciphertext bootstrapping
merge from Section 6 (`main.tex:768-823, 855`) of
Wonseok Choi, Jongmin Kim, and Jung Ho Ahn,
*Cheddar: A Swift Fully Homomorphic Encryption Library Designed for GPU Architectures*
(`arXiv:2407.13055`, `main.tex`).

## Main definitions

* `Papers.arxiv_2407_13055.applyAuto`: NTT-domain automorphism scatter moving column `i`
  to column `π i` (`main.tex:378`).
* `Papers.arxiv_2407_13055.packRealPair`: complex packing `u + i * v` for merged real
  bootstrapping (`main.tex:855`).

## Main results

* `Papers.arxiv_2407_13055.rationalRescale_exact` and
  `rationalRescale_centered_bconv_error`:
  exact divisibility, modular congruence, and approximation error bound `< d / 2` for rational
  rescaling `a' = (Q_add * a - b̃) / Q_drop` (`main.tex:775-777`).
* `Papers.arxiv_2407_13055.seqFusion2_intt_bconv_eq`:
  exact algebraic equivalence of `Seq.2` (fusing `Q_add`, BConv constant, and Montgomery
  conversions into INTT and the BConv matrix; `main.tex:781-785`).
* `Papers.arxiv_2407_13055.seqFusion3_rescale_limbs_eq`:
  exact algebraic equivalence of `Seq.3` (splitting `Q_add` multiplication between `Q_keep` and
  `Q_drop` limbs and merging into the final rescaling kernel; `main.tex:787-789`).
* `Papers.arxiv_2407_13055.parFusion4_automorphism_sum_eq` and
  `parFusion4_galois_ntt_eq`:
  exact equivalence of `Par.4` gather-based automorphism accumulation (Eq. (5), `main.tex:807-813`)
  with scatter-then-sum and algebraic Galois automorphisms in `Negacyclic`.
* `Papers.arxiv_2407_13055.mergedRealBts_recover_re`, `mergedRealBts_recover_im`,
  `mergedRealBts_error_bounds`:
  exact algebraic recovery and componentwise error bounds for merged real bootstrapping
  (`main.tex:855`).
-/

public section

namespace Papers.arxiv_2407_13055

open Cslib

/-! ### Section 5.1: Rational Rescaling Correctness and Error Bound (`main.tex:775-777`) -/

/-- Exact algebraic correctness and approximation error of rational rescaling (`main.tex:775-777`):
given `Q_drop > 0` coprime to `Q_new = Q_add * Q_keep`, an integer coefficient `a`, and a BConv
lift `bLift ≡ Q_add * a [ZMOD Q_drop]`:
1. `Q_drop` divides `Q_add * a - bLift`,
2. the exact quotient `a' = (Q_add * a - bLift) / Q_drop` satisfies
   `a' ≡ (Q_add * a - bLift) * Q_drop⁻¹ (mod Q_new)`, and
3. `|a' - (Q_add / Q_drop) * a| = |bLift| / Q_drop`. -/
theorem rationalRescale_exact {Q_keep Q_drop Q_add : ℕ} (hDrop : 0 < Q_drop)
    (hcop : Nat.Coprime Q_drop (Q_add * Q_keep)) (a bLift : ℤ)
    (hb : bLift ≡ (Q_add : ℤ) * a [ZMOD (Q_drop : ℤ)]) :
    let Q_new := Q_add * Q_keep
    let a' : ℤ := ((Q_add : ℤ) * a - bLift) / (Q_drop : ℤ)
    ((Q_drop : ℤ) ∣ ((Q_add : ℤ) * a - bLift)) ∧
      (a' : ZMod Q_new) =
        ((((Q_add : ℤ) * a - bLift) : ℤ) : ZMod Q_new) * ((Q_drop : ZMod Q_new)⁻¹) ∧
      |(a' : ℝ) - ((Q_add : ℝ) / (Q_drop : ℝ)) * (a : ℝ)| = |(bLift : ℝ)| / (Q_drop : ℝ) := by
  intro Q_new a'
  have hdvd : (Q_drop : ℤ) ∣ ((Q_add : ℤ) * a - bLift) := by
    exact (Int.modEq_iff_dvd.1 hb)
  have hmul_eq : a' * (Q_drop : ℤ) = (Q_add : ℤ) * a - bLift :=
    Int.ediv_mul_cancel hdvd
  have hunit : (Q_drop : ZMod Q_new) * ((Q_drop : ZMod Q_new)⁻¹) = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime Q_drop Q_new).2 hcop)
  have hmod : (a' : ZMod Q_new) =
      ((((Q_add : ℤ) * a - bLift) : ℤ) : ZMod Q_new) * ((Q_drop : ZMod Q_new)⁻¹) := by
    have hcast : (a' : ZMod Q_new) * (Q_drop : ZMod Q_new) =
        ((((Q_add : ℤ) * a - bLift) : ℤ) : ZMod Q_new) := by
      simpa only [Int.cast_mul, Int.cast_natCast] using
        congrArg (Int.cast : ℤ → ZMod Q_new) hmul_eq
    calc
      (a' : ZMod Q_new)
          = (a' : ZMod Q_new) * ((Q_drop : ZMod Q_new) * ((Q_drop : ZMod Q_new)⁻¹)) := by
            rw [hunit, mul_one]
      _ = ((a' : ZMod Q_new) * (Q_drop : ZMod Q_new)) * ((Q_drop : ZMod Q_new)⁻¹) := by ring
      _ = ((((Q_add : ℤ) * a - bLift) : ℤ) : ZMod Q_new) * ((Q_drop : ZMod Q_new)⁻¹) := by
            rw [hcast]
  have hDropR : (0 : ℝ) < (Q_drop : ℝ) := Nat.cast_pos.2 hDrop
  have hDropNe : (Q_drop : ℝ) ≠ 0 := hDropR.ne'
  have hmulR : (a' : ℝ) * (Q_drop : ℝ) = (Q_add : ℝ) * (a : ℝ) - (bLift : ℝ) := by
    exact_mod_cast hmul_eq
  have hdiff :
      (a' : ℝ) - ((Q_add : ℝ) / (Q_drop : ℝ)) * (a : ℝ) = -(bLift : ℝ) / (Q_drop : ℝ) := by
    field_simp [hDropNe]
    linarith
  have herr :
      |(a' : ℝ) - ((Q_add : ℝ) / (Q_drop : ℝ)) * (a : ℝ)| = |(bLift : ℝ)| / (Q_drop : ℝ) := by
    rw [hdiff, abs_div, abs_neg, abs_of_pos hDropR]
  exact ⟨hdvd, hmod, herr⟩

/-- When the rational-rescaling BConv lift uses centered signed BConv over `d > 0` odd
pairwise coprime dropped primes `qDrop`, the rescaling rounding error is strictly bounded by
`d / 2` (`main.tex:665, 775-777`). -/
theorem rationalRescale_centered_bconv_error {d : ℕ} (hd : 0 < d) {qDrop : Fin d → ℕ}
    (hcopDrop : PairwiseCoprime qDrop) (hodd : ∀ j, Odd (qDrop j))
    {Q_keep Q_add : ℕ} (hcop : Nat.Coprime (rnsModulus qDrop) (Q_add * Q_keep)) (a : ℤ) :
    let Q_drop := rnsModulus qDrop
    let bLift := bconvCenteredLift qDrop (fun j ↦ ((Q_add : ℤ) * a : ZMod (qDrop j)))
    let a' : ℤ := ((Q_add : ℤ) * a - bLift) / (Q_drop : ℤ)
    |(a' : ℝ) - ((Q_add : ℝ) / (Q_drop : ℝ)) * (a : ℝ)| < (d : ℝ) / 2 := by
  intro Q_drop bLift a'
  have hpos : ∀ j, 0 < qDrop j := fun j ↦ by
    obtain ⟨k, hk⟩ := hodd j
    omega
  have hDropPos : 0 < Q_drop := rnsModulus_pos hpos
  have hbCongr : bLift ≡ (Q_add : ℤ) * a [ZMOD (Q_drop : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    apply (zmodRnsEquiv hcopDrop).injective
    funext j
    rw [zmodRnsEquiv_apply, zmodRnsEquiv_apply, zmodRnsHom_intCast, zmodRnsHom_intCast]
    simpa only [bLift, Int.cast_mul, Int.cast_natCast] using
      bconvCenteredLift_modEq hcopDrop hpos (fun k ↦ ((Q_add : ℤ) * a : ZMod (qDrop k))) j
  have herr := (rationalRescale_exact hDropPos hcop a bLift hbCongr).2.2
  have hboundZ : 2 * |bLift| < (d : ℤ) * (Q_drop : ℤ) :=
    two_mul_abs_bconvCenteredLift_lt hd hodd _
  have hboundR : 2 * |(bLift : ℝ)| < (d : ℝ) * (Q_drop : ℝ) := by
    exact_mod_cast hboundZ
  have hDropR : (0 : ℝ) < (Q_drop : ℝ) := Nat.cast_pos.2 hDropPos
  rw [herr, div_lt_div_iff₀ hDropR (by norm_num : (0 : ℝ) < 2)]
  linarith

/-! ### Section 5.1: Sequential Fusion `Seq.2` and `Seq.3` (`main.tex:781-789`) -/

/-- Algebraic equivalence of Sequential Fusion `Seq.2` (`main.tex:781-785`):
for an input limb in Montgomery form `aMont = (2^32 : ZMod q) • negacyclicNTT ψ a`,
absorbing `(2^32)⁻¹`, `Q_add`, and the BConv constant `hatQ⁻¹` directly into the INTT final
scalar `invN` and pre-multiplying the BConv matrix entries by `2^32` yields the exact same
Montgomery-form BConv output as unfused execution with explicit Montgomery conversions,
eliminating Montgomery conversion kernels entirely. -/
theorem seqFusion2_intt_bconv_eq {L α N : ℕ}
    (q : Fin L → ℕ) (p : Fin α → ℕ)
    (ψq : ∀ j : Fin L, ZMod (q j)) (invNq : ∀ j : Fin L, ZMod (q j))
    (Q_add : ℕ)
    (aNTT : ∀ j : Fin L, Fin N → ZMod (q j))
    (i : Fin α) (k : Fin N) :
    let aMont : ∀ j : Fin L, Fin N → ZMod (q j) :=
      fun j idx ↦ (2 ^ 32 : ZMod (q j)) * aNTT j idx
    -- Unfused: convert out of Montgomery -> multiply by Q_add -> INTT -> BConv const -> BConv ->
    -- convert into Montgomery
    let unfusedScaled : ∀ j : Fin L, ZMod (q j) := fun j ↦
      (negacyclicINTT (ψq j) (invNq j)
        (fun idx ↦ (Q_add : ZMod (q j)) * ((2 ^ 32 : ZMod (q j))⁻¹ * aMont j idx))).coeffs k *
        ((rnsHat q j : ZMod (q j))⁻¹)
    let unfusedOut : ZMod (p i) :=
      (2 ^ 32 : ZMod (p i)) *
        ∑ j : Fin L, ((unfusedScaled j).val : ZMod (p i)) * (rnsHat q j : ZMod (p i))
    -- Fused (Seq.2): absorb `2^{-32} * Q_add * hatQ⁻¹` into INTT's final scalar `invN`,
    -- and absorb `2^32` into the BConv matrix constants `(Q/q_j) * 2^32 mod p_i`
    let fusedInvN : ∀ j : Fin L, ZMod (q j) := fun j ↦
      invNq j * ((2 ^ 32 : ZMod (q j))⁻¹ * (Q_add : ZMod (q j)) * ((rnsHat q j : ZMod (q j))⁻¹))
    let fusedScaled : ∀ j : Fin L, ZMod (q j) := fun j ↦
      (negacyclicINTT (ψq j) (fusedInvN j) (aMont j)).coeffs k
    let fusedOut : ZMod (p i) :=
      ∑ j : Fin L, ((fusedScaled j).val : ZMod (p i)) *
        ((rnsHat q j : ZMod (p i)) * (2 ^ 32 : ZMod (p i)))
    fusedOut = unfusedOut := by
  intro aMont unfusedScaled unfusedOut fusedInvN fusedScaled fusedOut
  have hscaled : ∀ j : Fin L, fusedScaled j = unfusedScaled j := by
    intro j
    have hfun : (fun idx ↦ (Q_add : ZMod (q j)) * ((2 ^ 32 : ZMod (q j))⁻¹ * aMont j idx)) =
        (fun idx ↦ ((Q_add : ZMod (q j)) * ((2 ^ 32 : ZMod (q j))⁻¹)) * aMont j idx) := by
      funext idx
      ring
    simp only [fusedScaled, unfusedScaled, fusedInvN]
    rw [coeffs_negacyclicINTT_mul_scale, hfun]
    conv_rhs => rw [coeffs_negacyclicINTT_const_mul]
    ring
  simp only [fusedOut, unfusedOut, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hscaled j]
  ring

/-- Algebraic equivalence of Sequential Fusion `Seq.3` (`main.tex:787-789`):
splitting the upfront `Q_add` multiplication into `{Q_drop}`-limbs (absorbed into INTT before
ModSwitch) and `{Q_keep}`-limbs (merged into the final rescaling kernel
`a_keep * (Q_add * Q_drop⁻¹) - b̂_keep * Q_drop⁻¹`), while computing `-b̂_add * Q_drop⁻¹` on
`Q_add`-limbs, produces the exact same output on every limb of `Q_new = Q_add * Q_keep`. -/
theorem seqFusion3_rescale_limbs_eq {L_keep L_add N : ℕ}
    (qKeep : Fin L_keep → ℕ) (qAdd : Fin L_add → ℕ) (Q_drop : ℕ)
    (aKeep : ∀ j : Fin L_keep, Fin N → ZMod (qKeep j))
    (bHatKeep : ∀ j : Fin L_keep, Fin N → ZMod (qKeep j))
    (bHatAdd : ∀ i : Fin L_add, Fin N → ZMod (qAdd i)) :
    let Q_add : ℕ := rnsModulus qAdd
    -- Unfused rescaling outputs on Q_keep and Q_add limbs
    let unfusedKeep : ∀ j : Fin L_keep, Fin N → ZMod (qKeep j) := fun j idx ↦
      ((Q_add : ZMod (qKeep j)) * aKeep j idx - bHatKeep j idx) * ((Q_drop : ZMod (qKeep j))⁻¹)
    let unfusedAdd : ∀ i : Fin L_add, Fin N → ZMod (qAdd i) := fun i idx ↦
      ((Q_add : ZMod (qAdd i)) * 0 - bHatAdd i idx) * ((Q_drop : ZMod (qAdd i))⁻¹)
    -- Fused (Seq.3): precomputed `Q_add * Q_drop⁻¹` merged into the final subtraction kernel
    let fusedKeep : ∀ j : Fin L_keep, Fin N → ZMod (qKeep j) := fun j idx ↦
      aKeep j idx * ((Q_add : ZMod (qKeep j)) * ((Q_drop : ZMod (qKeep j))⁻¹)) -
        bHatKeep j idx * ((Q_drop : ZMod (qKeep j))⁻¹)
    let fusedAdd : ∀ i : Fin L_add, Fin N → ZMod (qAdd i) := fun i idx ↦
      -bHatAdd i idx * ((Q_drop : ZMod (qAdd i))⁻¹)
    fusedKeep = unfusedKeep ∧ fusedAdd = unfusedAdd := by
  intro Q_add unfusedKeep unfusedAdd fusedKeep fusedAdd
  constructor
  · funext j idx
    simp only [fusedKeep, unfusedKeep]
    ring
  · funext i idx
    simp only [fusedAdd, unfusedAdd]
    ring

/-! ### Section 5.2: Parallel Fusion `Par.4` — Automorphism Accumulation (Eq. (5)) -/

/-- Applying a column permutation `π` to an `L × N` RNS-NTT polynomial moves column `i`
to position `π i` (`main.tex:378`), so output slot `j` reads from `π.symm j`. -/
def applyAuto {L N : ℕ} {R : Fin L → Type*} (π : Equiv.Perm (Fin N))
    (a : ∀ l : Fin L, Fin N → R l) : ∀ l : Fin L, Fin N → R l :=
  fun l i ↦ a l (π.symm i)

/-- Column `i` of `a` lands at column `π i` in `applyAuto π a` (`main.tex:378`). -/
@[simp]
theorem applyAuto_apply_perm {L N : ℕ} {R : Fin L → Type*} (π : Equiv.Perm (Fin N))
    (a : ∀ l : Fin L, Fin N → R l) (l : Fin L) (i : Fin N) :
    applyAuto π a l (π i) = a l i := by
  simp [applyAuto]

/-- Exact equivalence of Parallel Fusion `Par.4` (Eq. (5), `main.tex:807-813`):
accumulating `K` independently permuted polynomials `φ_{r_1}(a_1) + ⋯ + φ_{r_K}(a_K)` equals
the single-kernel gather accumulation `a_res[j][i] = ∑ t, a_t[j][φ_{r_t}⁻¹(i)]` where
`φ_r⁻¹ = φ_{-r}`. -/
theorem parFusion4_automorphism_sum_eq {K L N : ℕ} (hN : 0 < N) (h5 : Nat.Coprime 5 (2 * N))
    {R : Fin L → Type*} [∀ l, AddCommMonoid (R l)]
    (r : Fin K → ℤ) (a : Fin K → ∀ l : Fin L, Fin N → R l) (l : Fin L) (i : Fin N) :
    (∑ t : Fin K, applyAuto (automorphismPerm N hN h5 (r t)) (a t)) l i =
      ∑ t : Fin K, a t l (automorphismIdx N hN h5 (-r t) i) := by
  simp only [Finset.sum_apply, applyAuto, automorphismPerm_symm, automorphismPerm_apply]

/-- Polynomial-ring form of Parallel Fusion `Par.4` (Eq. (5), `main.tex:807-813`):
the NTT of a sum of Galois-automorphism polynomials `∑ t, galoisAut u_t (p_t)` at slot `i`
equals the gather-accumulation `∑ t, negacyclicNTT ψ (p_t) (φ_{-r_t}(i))`. -/
theorem parFusion4_galois_ntt_eq {K N : ℕ} [NeZero N] (h5 : Nat.Coprime 5 (2 * N))
    {R : Type*} [CommRing R] {ψ : R} (hψ : ψ ^ N = -1)
    (r : Fin K → ℤ) (p : Fin K → Negacyclic R N) (i : Fin N) :
    let hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    let u : Fin K → ℕ := fun t ↦
      ((unitFive N h5 ^ r t : (ZMod (2 * N))ˣ) : ZMod (2 * N)).val
    negacyclicNTT ψ (∑ t : Fin K, galoisAut (u t) (p t)) i =
      ∑ t : Fin K, negacyclicNTT ψ (p t) (automorphismIdx N hN h5 (-r t) i) := by
  intro hN u
  have hhom : negacyclicNTT ψ (∑ t : Fin K, galoisAut (u t) (p t)) i =
      ∑ t : Fin K, negacyclicNTT ψ (galoisAut (u t) (p t)) i := by
    rw [← negacyclicNTTHom_apply hN hψ, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun t _ ↦ negacyclicNTTHom_apply hN hψ _ i
  rw [hhom]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hinv : automorphismIdx N hN h5 (r t) (automorphismIdx N hN h5 (-r t) i) = i := by
    rw [automorphismIdx_add, add_neg_cancel, automorphismIdx_zero]
  conv_lhs => rw [← hinv]
  exact negacyclicNTT_galoisAut h5 hψ (r t) (p t) (automorphismIdx N hN h5 (-r t) i)

/-! ### Section 6: Merged Bootstrapping of Two Real Vectors (`main.tex:855`) -/

/-- Complex packing `w = u + i * v` of two real message vectors for merged bootstrapping
(`main.tex:855`). -/
noncomputable def packRealPair {M : ℕ} (u v : Fin M → ℝ) : Fin M → ℂ :=
  fun k ↦ (u k : ℂ) + Complex.I * (v k : ℂ)

/-- Exact recovery of the first real vector `u` from `w = u + i * v` via conjugation:
`(w + conj w) / 2 = u` (`main.tex:855`). -/
theorem mergedRealBts_recover_re {M : ℕ} (u v : Fin M → ℝ) (k : Fin M) :
    (packRealPair u v k + star (packRealPair u v k)) / 2 = (u k : ℂ) := by
  simp only [packRealPair, RCLike.star_def, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  ring

/-- Exact recovery of the second real vector `v` from `w = u + i * v` via conjugation:
`(w - conj w) / (2i) = v` (`main.tex:855`). -/
theorem mergedRealBts_recover_im {M : ℕ} (u v : Fin M → ℝ) (k : Fin M) :
    (packRealPair u v k - star (packRealPair u v k)) / (2 * Complex.I) = (v k : ℂ) := by
  simp only [packRealPair, RCLike.star_def, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

/-- Error bound for merged real bootstrapping (`main.tex:855`):
if bootstrapping `u + i * v` incurs complex error `ε` with `‖ε k‖ ≤ B`, then extracting the
real and imaginary parts recovers both `u` and `v` within error `B`. -/
theorem mergedRealBts_error_bounds {M : ℕ} (u v : Fin M → ℝ) (ε : Fin M → ℂ) {B : ℝ}
    (hε : ∀ k, ‖ε k‖ ≤ B) (k : Fin M) :
    |(packRealPair u v k + ε k).re - u k| ≤ B ∧
      |(packRealPair u v k + ε k).im - v k| ≤ B := by
  have hre : (packRealPair u v k + ε k).re - u k = (ε k).re := by
    simp [packRealPair]
  have him : (packRealPair u v k + ε k).im - v k = (ε k).im := by
    simp [packRealPair]
  rw [hre, him]
  exact ⟨le_trans (Complex.abs_re_le_norm (ε k)) (hε k),
    le_trans (Complex.abs_im_le_norm (ε k)) (hε k)⟩

end Papers.arxiv_2407_13055
