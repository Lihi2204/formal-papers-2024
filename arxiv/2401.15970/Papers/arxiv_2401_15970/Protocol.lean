module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshi Xu, Meng Li, Runsheng Wang,
   "HEQuant: Marrying Homomorphic Encryption and Quantization for Communication-Efficient
   Private Inference", arXiv:2401.15970, https://arxiv.org/abs/2401.15970. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Languages.Probabilistic.Sharing
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2401_15970.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.Ring

/-!
# HEQuant: 2PC Additive Secret Sharing, Blinding, and Polynomial Coefficient Packing

Formalizes the HE-based secure two-party computation (2PC) linear-layer protocol and polynomial
coefficient packing preliminaries of `arXiv:2401.15970` (Section 2.2, `main.tex:316-330`).

## Main definitions

- `sampleTensorShares`: 2-party additive secret sharing of an activation tensor `x : ι → ZMod P`,
  directly instantiating `Cslib.ProbComp.sampleAdditiveShares`.
- `twoPartyLinearLayerShares`: blinded 2PC linear-layer output share distribution where the server
  masks `L (xS + xC)` by a uniform random share `s : κ → ZMod P` (`main.tex:318-323`).

## Main results

- `sum_sampleTensorShares`, `serverShare_uniform`, `clientShare_uniform`: reconstruction
  `⟨x⟩^S + ⟨x⟩^C = x (mod P)` and perfect single-party privacy of additive shares.
- `twoPartyLinearLayer_correct`, `twoPartyLinearLayer_dist_eq_sampleAdditiveShares`,
  `twoPartyLinearLayer_clientView_uniform`: correctness, exact output-share distribution, and
  information-theoretic privacy of the server's private weights against an honest-but-curious
  client (`main.tex:259-260`, `main.tex:318-323`).
- `coeff_encode1DInput_mul_encode1DKernel`, `coeff_encodeConvInput_mul_encodeConvFilter`:
  Cheetah-style polynomial coefficient packing computes exact 1D and multi-channel 2D convolutions
  via polynomial multiplication (`main.tex:330`).
- `coeff_modByMonic_X_pow_add_one`, `coeff_negacyclic_conv2D`: exactness of multi-channel 2D
  convolution in the negacyclic RLWE polynomial ring `R[X] / (X^N + 1)` whenever `C * H * W ≤ N`
  (`main.tex:330`, `main.tex:807`).
-/

public section

namespace Papers.arxiv_2401_15970

open Cslib Cslib.Probability Polynomial

/-! ### Additive Secret Sharing and HE-Based 2PC Linear Layer (Section 2.2) -/

/-- Two-party additive secret sharing of an activation tensor `x : ι → ZMod P` (`main.tex:317`),
directly instantiating `Cslib.ProbComp.sampleAdditiveShares 2`.
Party `0` is the server (`⟨x⟩^S`) and party `1` is the client (`⟨x⟩^C`). -/
noncomputable def sampleTensorShares (P : ℕ) [NeZero P] {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → ZMod P) : ProbComp (Fin 2 → (ι → ZMod P)) :=
  ProbComp.sampleAdditiveShares 2 x

/-- Every sampled 2-party additive share pair reconstructs `x` modulo `P`:
`⟨x⟩^S + ⟨x⟩^C = x` (`main.tex:317`). -/
theorem sum_sampleTensorShares (P : ℕ) [NeZero P] {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → ZMod P) {shares : Fin 2 → (ι → ZMod P)}
    (h : shares ∈ (ProbComp.eval (sampleTensorShares P x)).support) :
    shares 0 + shares 1 = x := by
  have hsum := ProbComp.sum_sampleAdditiveShares (m := 2) x h
  simpa only [Fin.sum_univ_two] using hsum

/-- Marginal distribution of a single party `i : Fin 2` in `sampleTensorShares P x` is uniform
on `ι → ZMod P`, independent of the secret activation `x`. -/
theorem singlePartyShare_uniform (P : ℕ) [NeZero P] {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : Fin 2) (x : ι → ZMod P) :
    (ProbComp.eval (sampleTensorShares P x)).map (fun shares ↦ shares i) =
      PMF.uniformOfFintype (ι → ZMod P) := by
  have hne : ({i} : Finset (Fin 2)) ≠ Finset.univ := by
    intro heq
    have hcard := congrArg Finset.card heq
    simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hres := ProbComp.eval_restrict_sampleAdditiveShares (m := 2) ({i} : Finset (Fin 2)) hne x
  let e : (({i} : Finset (Fin 2)) → (ι → ZMod P)) ≃ (ι → ZMod P) :=
    { toFun := fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩
      invFun := fun v _ ↦ v
      left_inv := fun f ↦ by
        funext ⟨j, hj⟩
        have hji : j = i := Finset.mem_singleton.mp hj
        subst hji
        rfl
      right_inv := fun _ ↦ rfl }
  have hcomp : (fun shares : Fin 2 → (ι → ZMod P) ↦ shares i) =
      e ∘ ({i} : Finset (Fin 2)).restrict := rfl
  rw [sampleTensorShares, hcomp, ← PMF.map_comp, hres]
  exact PMF.uniformOfFintype_map_equiv e

/-- Output share distribution of the HE-based 2PC linear-layer protocol (`main.tex:318-323`):
given a linear operator `L` (e.g. Conv2D / MatMul) and additive input shares `xS, xC`, the server
samples a uniform random mask `s : κ → ZMod P`, retains `⟨y⟩^S = s`, and sends the blinded
ciphertext so the client decrypts `⟨y⟩^C = L (xS + xC) - s`. -/
noncomputable def twoPartyLinearLayerShares {P : ℕ} [NeZero P] {ι κ : Type}
    [Fintype κ] [DecidableEq κ] (L : (ι → ZMod P) →ₗ[ZMod P] (κ → ZMod P))
    (xS xC : ι → ZMod P) : ProbComp (Fin 2 → (κ → ZMod P)) :=
  (fun s ↦ ![s, L (xS + xC) - s]) <$> ProbComp.uniform (κ → ZMod P)

/-- Deterministic blinding correctness (`main.tex:318-323`): for any server mask `s` and additive
input shares `xS + xC = x`, the output shares `s` and `L xS + L xC - s` reconstruct `L x`. -/
theorem twoPartyLinearLayer_correct {P : ℕ} {ι κ : Type*}
    (L : (ι → ZMod P) →ₗ[ZMod P] (κ → ZMod P))
    (x xS xC : ι → ZMod P) (hx : xS + xC = x) (s : κ → ZMod P) :
    s + (L xS + L xC - s) = L x := by
  rw [← map_add L, hx, add_sub_cancel]

/-- Every output share pair produced by `twoPartyLinearLayerShares` sums to `L (xS + xC)`. -/
theorem sum_twoPartyLinearLayerShares {P : ℕ} [NeZero P] {ι κ : Type}
    [Fintype κ] [DecidableEq κ]
    (L : (ι → ZMod P) →ₗ[ZMod P] (κ → ZMod P)) (xS xC : ι → ZMod P)
    {out : Fin 2 → (κ → ZMod P)}
    (hout : out ∈ (ProbComp.eval (twoPartyLinearLayerShares L xS xC)).support) :
    out 0 + out 1 = L (xS + xC) := by
  rw [twoPartyLinearLayerShares, ProbComp.eval_map, PMF.mem_support_map_iff] at hout
  rcases hout with ⟨s, _, rfl⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_sub_cancel]

/-- The 2PC linear-layer blinding protocol outputs fresh uniformly random additive secret shares
of `L (xS + xC)`, identical in distribution to `sampleTensorShares P (L (xS + xC))`. -/
theorem twoPartyLinearLayer_dist_eq_sampleAdditiveShares {P : ℕ} [NeZero P]
    {ι κ : Type} [Fintype κ] [DecidableEq κ]
    (L : (ι → ZMod P) →ₗ[ZMod P] (κ → ZMod P)) (xS xC : ι → ZMod P) :
    ProbComp.eval (twoPartyLinearLayerShares L xS xC) =
      ProbComp.eval (sampleTensorShares P (L (xS + xC))) := by
  apply ProbComp.eq_eval_sampleAdditiveShares_of_sum_of_map_init (m := 2)
  · intro out hout
    rw [Fin.sum_univ_two]
    exact sum_twoPartyLinearLayerShares L xS xC hout
  · rw [twoPartyLinearLayerShares, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]
    let e : (κ → ZMod P) ≃ (Fin 1 → (κ → ZMod P)) :=
      { toFun := fun s _ ↦ s
        invFun := fun f ↦ f 0
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ by funext j; fin_cases j; rfl }
    have hfn : ProbComp.initOfShares 2 ∘ (fun s : κ → ZMod P ↦ ![s, L (xS + xC) - s]) = e := by
      funext s j
      fin_cases j
      rfl
    rw [hfn]
    exact PMF.uniformOfFintype_map_equiv e

/-- Honest-but-curious client-view privacy (`main.tex:259-260`, `main.tex:320-323`):
the client's decrypted output share `⟨y⟩^C = L(x) - s` is uniformly distributed on `κ → ZMod P`,
independent of the server's private weights `L` and private share `xS`. -/
theorem twoPartyLinearLayer_clientView_uniform {P : ℕ} [NeZero P]
    {ι κ : Type} [Fintype κ] [DecidableEq κ]
    (L : (ι → ZMod P) →ₗ[ZMod P] (κ → ZMod P)) (xS xC : ι → ZMod P) :
    (ProbComp.eval (twoPartyLinearLayerShares L xS xC)).map (fun out ↦ out 1) =
      PMF.uniformOfFintype (κ → ZMod P) := by
  rw [twoPartyLinearLayer_dist_eq_sampleAdditiveShares]
  exact singlePartyShare_uniform P 1 (L (xS + xC))

/-! ### Polynomial Coefficient Packing for 1D and 2D Convolutions (Section 2.2) -/

/-- 1D polynomial coefficient packing (`main.tex:330`): the `(j + Rk - 1)`-th coefficient of
`encode1DInput a * encode1DKernel w` equals the exact 1D convolution `conv1D a w j`. -/
theorem coeff_encode1DInput_mul_encode1DKernel {R : Type*} [Semiring R] {L Rk : ℕ}
    (a : Fin L → R) (w : Fin Rk → R) (j : ℕ) (hRk : 0 < Rk) (hj : j + Rk ≤ L) :
    (encode1DInput a * encode1DKernel w).coeff (j + Rk - 1) = conv1D a w j hj := by
  rw [coeff_mul, conv1D_eq_sum]
  have hbi : ∀ r : Fin Rk, (j + r.1, Rk - 1 - r.1) ∈ Finset.antidiagonal (j + Rk - 1) := by
    intro r
    rw [Finset.mem_antidiagonal]
    omega
  rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun r : Fin Rk ↦ (j + r.1, Rk - 1 - r.1)))
      (s₂ := Finset.antidiagonal (j + Rk - 1))]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [coeff_encode1DInput, coeff_encode1DKernel]
      have h1 : j + r.1 < L := by omega
      have h2 : Rk - 1 - r.1 < Rk := by omega
      have hr : (⟨Rk - 1 - (Rk - 1 - r.1), by omega⟩ : Fin Rk) = r := by
        apply Fin.ext
        have hr2 := r.2
        dsimp only
        omega
      simp only [h1, h2, ↓reduceDIte, hr]
    · intro r₁ _ r₂ _ heq
      have hfst := congrArg Prod.fst heq
      dsimp only at hfst
      exact Fin.ext (by omega)
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
    exact hbi r
  · intro p hp hnot
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_encode1DKernel]
    split_ifs with hp2
    · exfalso
      apply hnot
      refine Finset.mem_image.mpr ⟨⟨Rk - 1 - p.2, by omega⟩, Finset.mem_univ _, ?_⟩
      ext <;> dsimp only <;> omega
    · rw [mul_zero]

/-- Multi-channel 2D polynomial coefficient packing (`main.tex:330`):
in the polynomial ring `R[X]`, the coefficient of `encodeConvInput x * encodeConvFilter H W w`
at `convOutputIndex C H W Rh Rw h u` equals the exact multi-channel 2D convolution
`conv2D x w h u hh hu`. -/
theorem coeff_encodeConvInput_mul_encodeConvFilter {R : Type*} [Semiring R]
    {C H W Rh Rw : ℕ} (x : Fin C → Fin H → Fin W → R)
    (w : Fin C → Fin Rh → Fin Rw → R) (h u : ℕ)
    (hh : h + Rh ≤ H) (hu : u + Rw ≤ W) :
    (encodeConvInput x * encodeConvFilter H W w).coeff (convOutputIndex C H W Rh Rw h u) =
      conv2D x w h u hh hu := by
  rw [coeff_mul_encodeConvFilter, conv2D_eq_sum]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only
  have hsum := filterDeg_add_flat3D_eq_convOutputIndex (H := H) (W := W) c r t h u
  have hle : (C - 1 - c.1) * (H * W) + (Rh - 1 - r.1) * W + (Rw - 1 - t.1) ≤
      convOutputIndex C H W Rh Rw h u := by omega
  have hsub :
      convOutputIndex C H W Rh Rw h u -
        ((C - 1 - c.1) * (H * W) + (Rh - 1 - r.1) * W + (Rw - 1 - t.1)) =
      c.1 * (H * W) + (h + r.1) * W + (u + t.1) := by omega
  simp only [hle, ↓reduceIte, hsub]
  rw [coeff_encodeConvInput_flat x c ⟨h + r.1, by omega⟩ ⟨u + t.1, by omega⟩]

/-! ### Negacyclic RLWE Polynomial Ring `R[X] / (X^N + 1)` Exactness -/

private theorem coeff_finSum_monomial {R : Type*} [Semiring R] (N : ℕ) (f : Fin N → R) (k : ℕ) :
    (∑ i : Fin N, monomial i.1 (f i)).coeff k = if h : k < N then f ⟨k, h⟩ else 0 := by
  classical
  simp only [finsetSum_coeff, coeff_monomial]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · exact Finsupp.single_eq_same
    · intro i _ hi
      exact Finsupp.single_eq_of_ne fun h ↦ hi (Fin.ext h.symm)
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · apply Finset.sum_eq_zero
    intro i _
    exact Finsupp.single_eq_of_ne fun h ↦ hk (h ▸ i.2)

private theorem degree_finSum_monomial_lt {R : Type*} [Semiring R]
    {N : ℕ} (f : Fin N → R) :
    (∑ i : Fin N, monomial i.1 (f i)).degree < (N : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_finSum_monomial]
  have hnot : ¬ m < N := by omega
  simp only [hnot, ↓reduceDIte]

/-- Coefficient formula for negacyclic reduction modulo `X^N + 1` on any polynomial of degree
strictly less than `2 * N`: for every `k < N`,
`(p %ₘ (X^N + 1)).coeff k = p.coeff k - p.coeff (k + N)`. -/
theorem coeff_modByMonic_X_pow_add_one {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N)
    (p : R[X]) (hp : ∀ j, 2 * N ≤ j → p.coeff j = 0) {k : ℕ} (hk : k < N) :
    (p %ₘ (X ^ N + 1)).coeff k = p.coeff k - p.coeff (k + N) := by
  nontriviality R
  let q₀ : R[X] := ∑ i : Fin N, monomial i.1 (p.coeff i.1)
  let q₁ : R[X] := ∑ i : Fin N, monomial i.1 (p.coeff (i.1 + N))
  have hmonic : (X ^ N + 1 : R[X]).Monic := by
    simpa only [map_one] using (monic_X_pow_add_C (R := R) (a := (1 : R)) (Nat.ne_of_gt hN))
  have hdegMod : (X ^ N + 1 : R[X]).degree = (N : WithBot ℕ) := by
    have h1 : (1 : R[X]).degree < (X ^ N : R[X]).degree := by
      rw [degree_X_pow, degree_one]
      exact_mod_cast hN
    rw [degree_add_eq_left_of_degree_lt h1, degree_X_pow]
  have hdecomp : p = (q₀ - q₁) + (X ^ N + 1) * q₁ := by
    ext j
    simp only [coeff_add, coeff_sub, add_mul, one_mul, coeff_X_pow_mul']
    by_cases hj1 : j < N
    · have hnj : ¬ N ≤ j := by omega
      simp only [q₀, q₁, coeff_finSum_monomial, hj1, hnj, ↓reduceDIte, ↓reduceIte]
      ring
    · by_cases hj2 : j < 2 * N
      · have hle : N ≤ j := by omega
        have hjN : j - N < N := by omega
        have hsub : j - N + N = j := Nat.sub_add_cancel hle
        simp only [q₀, q₁, coeff_finSum_monomial, hj1, hle, hjN, hsub, ↓reduceDIte, ↓reduceIte]
        ring
      · have hle : N ≤ j := by omega
        have hnjN : ¬ j - N < N := by omega
        have hp0 : p.coeff j = 0 := hp j (by omega)
        simp only [q₀, q₁, coeff_finSum_monomial, hj1, hle, hnjN, hp0, ↓reduceDIte, ↓reduceIte]
        ring
  have hdvd : (X ^ N + 1 : R[X]) ∣ p - (q₀ - q₁) := ⟨q₁, by rw [hdecomp]; ring⟩
  have hmod1 : p %ₘ (X ^ N + 1) = (q₀ - q₁) %ₘ (X ^ N + 1) :=
    modByMonic_eq_of_dvd_sub hmonic hdvd
  have hdegSub : (q₀ - q₁).degree < (X ^ N + 1 : R[X]).degree := by
    rw [hdegMod]
    calc (q₀ - q₁).degree ≤ max q₀.degree q₁.degree := degree_sub_le q₀ q₁
      _ < (N : WithBot ℕ) := max_lt (degree_finSum_monomial_lt _)
          (degree_finSum_monomial_lt _)
  have hmod2 : (q₀ - q₁) %ₘ (X ^ N + 1) = q₀ - q₁ :=
    (modByMonic_eq_self_iff hmonic).mpr hdegSub
  rw [hmod1, hmod2, coeff_sub]
  simp only [q₀, q₁, coeff_finSum_monomial, hk, ↓reduceDIte]

/-- Negacyclic RLWE polynomial multiplication exactness for multi-channel 2D convolution
(`main.tex:330`, `main.tex:807`): whenever `C * H * W ≤ N`, reducing
`encodeConvInput x * encodeConvFilter H W w` modulo `X^N + 1` introduces **zero** wrap-around
interference at every valid output index `convOutputIndex C H W Rh Rw h u`, recovering
`conv2D x w h u hh hu` identically. -/
theorem coeff_negacyclic_conv2D {R : Type*} [CommRing R] {N C H W Rh Rw : ℕ}
    (x : Fin C → Fin H → Fin W → R) (w : Fin C → Fin Rh → Fin Rw → R)
    (h u : ℕ) (hC : 0 < C) (hRh : 0 < Rh) (hRw : 0 < Rw)
    (hh : h + Rh ≤ H) (hu : u + Rw ≤ W) (hfit : C * (H * W) ≤ N) :
    ((encodeConvInput x * encodeConvFilter H W w) %ₘ (X ^ N + 1)).coeff
      (convOutputIndex C H W Rh Rw h u) = conv2D x w h u hh hu := by
  have hH : 0 < H := by omega
  have hW : 0 < W := by omega
  have hCHW : 0 < C * (H * W) := Nat.mul_pos hC (Nat.mul_pos hH hW)
  have hN : 0 < N := lt_of_lt_of_le hCHW hfit
  have hidx_lt : convOutputIndex C H W Rh Rw h u < N :=
    lt_of_lt_of_le (convOutputIndex_lt hC hRh hRw hh hu) hfit
  have hdeg2N : ∀ j, 2 * N ≤ j → (encodeConvInput x * encodeConvFilter H W w).coeff j = 0 := by
    intro j hj
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro ab hab
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : C * (H * W) ≤ ab.1
    · rw [coeff_encodeConvInput_eq_zero_of_ge x ha, zero_mul]
    · have hb : (C - 1) * (H * W) + (Rh - 1) * W + (Rw - 1) < ab.2 := by
        have hlt := filterMaxDeg_lt (C := C) (H := H) (W := W) (Rh := Rh) (Rw := Rw)
          hC hRh hRw (by omega) (by omega)
        omega
      rw [coeff_encodeConvFilter_eq_zero_of_gt w hb, mul_zero]
  rw [coeff_modByMonic_X_pow_add_one hN _ hdeg2N hidx_lt]
  have hwrap : (encodeConvInput x * encodeConvFilter H W w).coeff
      (convOutputIndex C H W Rh Rw h u + N) = 0 := by
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro ab hab
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : C * (H * W) ≤ ab.1
    · rw [coeff_encodeConvInput_eq_zero_of_ge x ha, zero_mul]
    · have hb : (C - 1) * (H * W) + (Rh - 1) * W + (Rw - 1) < ab.2 := by
        have hge := filterMaxDeg_le_convOutputIndex C H W Rh Rw h u
        omega
      rw [coeff_encodeConvFilter_eq_zero_of_gt w hb, mul_zero]
  rw [hwrap, sub_zero]
  exact coeff_encodeConvInput_mul_encodeConvFilter x w h u hh hu

end Papers.arxiv_2401_15970
