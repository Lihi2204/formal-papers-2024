module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Tasbihi, Frank R. Kschischang, "On
   Binary Shadow Codes", arXiv:2408.09287 (v1), https://arxiv.org/abs/2408.09287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.PowerBasis

/-!
# RS–RM Concatenation: Construction, Theorem 5, and Corollary 2

This module formalizes Section 5 of Amir Tasbihi and Frank R. Kschischang,
*"On Binary Shadow Codes"* (`arXiv:2408.09287v1`).

## Main declarations

1. **Coordinate isomorphisms and inner $\mathrm{RM}(1, m)$ encoder** (Section 5, lines 498–526):
   - `coordEquivOfFinrank`, `nonempty_coordEquivOfFinrank`, `powerBasisCoordEquiv`, and
     `powerBasisCoordEquiv_apply`: $\mathbb{F}_2$-linear isomorphisms $\Theta : \mathbb{F}_2^{m+1}
     \simeq_{\mathbb{F}_2} F$.
   - `rmFirstOrderEncode`, `range_rmFirstOrderEncode`, `injective_rmFirstOrderEncode`,
     `rmFirstOrderEquiv`, `finrank_reedMullerCode_one`: the first-order binary Reed–Muller linear
     encoder of dimension $m + 1$ and minimum distance $2^{m-1}$.
2. **Concatenated RS–RM code, Theorem 5, and Corollary 2** (`\label{thm:rmrs}`, Eqs. (21)–(23)):
   - `concatRSRMMap`, `injective_concatRSRMMap`, `concatRSRMCode`: the concatenated binary linear
     code $\mathcal{C}_{\mathrm{con}}(N, K, m)$.
   - `card_concatRSRMIndex`, `finrank_concatRSRMCode`, `hammingNorm_concatRSRMMap_ge`,
     `le_hammingNorm_of_mem_concatRSRMCode`, `thm_rmrs_minDist_ge`, and
     `hammingMinDist_concatRSRMCode_eq`: Theorem 5 proving block length $N 2^m$, dimension
     $K(m + 1)$, lower bound $d_{\min} \ge (N - K + 1)2^{m-1}$, and exact equality when
     $N - K + 1 < |F| - 1$ (in particular whenever $N \le 2^m$ and $|F| = 2^{m+1}$).
   - `rsRate`, `concatRate`, `concatRelDist`, `cor_concatRate_eq`, `cor_concatRelDist_ge`:
     Corollary 2 (Eqs. (22)–(23)).
3. **Concrete Non-Vacuity Witness**: `nonvacuity_concatRSRMCode_gf4` over $\mathbb{F}_4$.

## Source correspondence
- Section 5 (`main.tex` lines 475–573, Figure 2 `rsrmv2.pdf`), Theorem 5 (`thm:rmrs`),
  Corollary 2, Eqs. (21)–(23), `arXiv:2408.09287v1`.

## Formalization Notes
None.
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2408_09287

/-! ### 1. Coordinate Isomorphisms and Inner $\mathrm{RM}(1, m)$ Encoder -/

/-- Canonical $\mathbb{F}_2$-linear coordinate isomorphism
$\Theta : \mathbb{F}_2^{m+1} \simeq_{\mathbb{F}_2} F$ for a field $F$ of degree $m + 1$ over
$\mathbb{F}_2$. -/
def coordEquivOfFinrank {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ}
    (hdim : Module.finrank (ZMod 2) F = m + 1) : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F :=
  have : Module.Finite (ZMod 2) F := Module.finite_of_finrank_pos (by omega)
  (Module.finBasisOfFinrankEq (ZMod 2) F hdim).equivFun.symm

/-- Existence of an $\mathbb{F}_2$-linear coordinate isomorphism
`(Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F` when `Module.finrank (ZMod 2) F = m + 1`. -/
theorem nonempty_coordEquivOfFinrank {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ}
    (hdim : Module.finrank (ZMod 2) F = m + 1) :
    Nonempty ((Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F) := ⟨coordEquivOfFinrank hdim⟩

/-- Concrete power-basis coordinate isomorphism $\Theta_\alpha(\bm{v}) = \sum_{i=0}^m v_i \alpha^i$
(Section 5, lines 505–510). -/
def powerBasisCoordEquiv {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ}
    (pb : PowerBasis (ZMod 2) F) (hdim : pb.dim = m + 1) : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F :=
  (pb.basis.reindex (finCongr hdim)).equivFun.symm

/-- Explicit power-sum evaluation formula for `powerBasisCoordEquiv`. -/
theorem powerBasisCoordEquiv_apply {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ}
    (pb : PowerBasis (ZMod 2) F) (hdim : pb.dim = m + 1) (v : Fin (m + 1) → ZMod 2) :
    powerBasisCoordEquiv pb hdim v = ∑ i : Fin (m + 1), v i • pb.gen ^ (i : ℕ) := by
  rw [powerBasisCoordEquiv, Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Module.Basis.reindex_apply, finCongr_symm_apply, PowerBasis.basis_eq_pow]; rfl

/-- Explicit first-order binary Reed–Muller linear evaluation encoder
$\mathrm{RM}(1, m) : \mathbb{F}_2^{m+1} \to (\mathbb{F}_2^m \to \mathbb{F}_2)$ sending
$v = (v_0, v_1, \ldots, v_m)$ to $x \mapsto v_0 + \sum_{j=0}^{m-1} v_{j+1} x_j$. -/
def rmFirstOrderEncode (m : ℕ) :
    (Fin (m + 1) → ZMod 2) →ₗ[ZMod 2] ((Fin m → ZMod 2) → ZMod 2) where
  toFun v x := v 0 + ∑ j : Fin m, v j.succ * x j
  map_add' u v := by ext x; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
  map_smul' c v := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum,
      mul_assoc]

@[simp]
theorem rmFirstOrderEncode_apply (m : ℕ) (v : Fin (m + 1) → ZMod 2) (x : Fin m → ZMod 2) :
    rmFirstOrderEncode m v x = v 0 + ∑ j : Fin m, v j.succ * x j := by rfl

private def rmFirstOrderExp (m : ℕ) : Fin (m + 1) → (Fin m → ℕ) :=
  Fin.cases 0 (fun j k ↦ if k = j then 1 else 0)

private lemma rmFirstOrderExp_mem (m : ℕ) (t : Fin (m + 1)) :
    rmFirstOrderExp m t ∈ TauCeti.reducedExponentsLE (Fintype.card (ZMod 2)) 1 m := by
  rw [TauCeti.mem_reducedExponentsLE_iff, ZMod.card]
  refine Fin.cases (by simp [rmFirstOrderExp]) (fun j ↦ ⟨fun k ↦ ?_, by simp [rmFirstOrderExp]⟩) t
  simp only [rmFirstOrderExp, Fin.cases_succ]; split_ifs <;> omega

private lemma monomialFun_rmFirstOrderExp_zero (m : ℕ) (x : Fin m → ZMod 2) :
    TauCeti.monomialFun (ZMod 2) (rmFirstOrderExp m 0) x = 1 := by simp [rmFirstOrderExp]

private lemma monomialFun_rmFirstOrderExp_succ (m : ℕ) (j : Fin m) (x : Fin m → ZMod 2) :
    TauCeti.monomialFun (ZMod 2) (rmFirstOrderExp m j.succ) x = x j := by
  rw [TauCeti.monomialFun_apply]; simp only [rmFirstOrderExp, Fin.cases_succ]
  rw [Finset.prod_eq_single j (fun k _ hkj ↦ by simp [hkj])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]; simp

private def rmFirstOrderIndexEquiv (m : ℕ) :
    Fin (m + 1) ≃ {i // i ∈ TauCeti.reducedExponentsLE (Fintype.card (ZMod 2)) 1 m} :=
  Equiv.ofBijective (fun t ↦ ⟨rmFirstOrderExp m t, rmFirstOrderExp_mem m t⟩)
    ⟨fun t₁ t₂ h ↦ by
      have hval : rmFirstOrderExp m t₁ = rmFirstOrderExp m t₂ := congrArg Subtype.val h
      induction t₁ using Fin.cases with
      | zero =>
        induction t₂ using Fin.cases with
        | zero => rfl
        | succ j₂ => have h0 := congrFun hval j₂; simp [rmFirstOrderExp] at h0
      | succ j₁ =>
        induction t₂ using Fin.cases with
        | zero => have h0 := congrFun hval j₁; simp [rmFirstOrderExp] at h0
        | succ j₂ =>
          have hj := congrFun hval j₁
          simp only [rmFirstOrderExp, Fin.cases_succ, ↓reduceIte] at hj
          by_cases h12 : j₁ = j₂
          · exact congrArg Fin.succ h12
          · simp [h12] at hj,
     fun ⟨i, hi⟩ ↦ by
      rcases TauCeti.mem_reducedExponentsLE_iff.mp hi with ⟨hlt, hsum⟩
      rw [ZMod.card] at hlt
      have hsum_nat : ∑ j : Fin m, i j ≤ 1 := Int.le_of_ofNat_le_ofNat (by simpa using hsum)
      by_cases hz : ∑ j : Fin m, i j = 0
      · have hi0 : ∀ j : Fin m, i j = 0 :=
          fun j ↦ (Finset.sum_eq_zero_iff.mp hz) j (Finset.mem_univ j)
        exact ⟨0, Subtype.ext (funext fun j ↦ by simp [rmFirstOrderExp, hi0 j])⟩
      · have hex : ∃ j : Fin m, i j ≠ 0 := by
          by_contra hall; push Not at hall; exact hz (Finset.sum_eq_zero fun j _ ↦ hall j)
        rcases hex with ⟨j₀, hj₀⟩
        have hij₀ : i j₀ = 1 := by have := hlt j₀; omega
        refine ⟨j₀.succ, Subtype.ext (funext fun k ↦ ?_)⟩
        simp only [rmFirstOrderExp, Fin.cases_succ]
        by_cases hkj : k = j₀
        · subst hkj; simp [hij₀]
        · rw [ite_eq_right hkj]
          have hpair := Finset.sum_le_sum_of_subset
            (Finset.subset_univ ({j₀, k} : Finset (Fin m))) (f := i)
          rw [Finset.sum_pair (Ne.symm hkj)] at hpair; omega⟩

@[simp]
private lemma coe_rmFirstOrderIndexEquiv (m : ℕ) (t : Fin (m + 1)) :
    (rmFirstOrderIndexEquiv m t : Fin m → ℕ) = rmFirstOrderExp m t := rfl

private lemma rmFirstOrderEncode_eq_basis_equivFun_symm (m : ℕ) (v : Fin (m + 1) → ZMod 2) :
    rmFirstOrderEncode m v =
      (((TauCeti.reedMullerCodeBasis (ZMod 2) 1 m).reindex
        (rmFirstOrderIndexEquiv m).symm).equivFun.symm v : (Fin m → ZMod 2) → ZMod 2) := by
  ext x
  rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Finset.sum_apply, Fin.sum_univ_succ,
    rmFirstOrderEncode_apply]
  simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, Module.Basis.reindex_apply,
    Equiv.symm_symm, TauCeti.coe_reedMullerCodeBasis_apply, coe_rmFirstOrderIndexEquiv,
    monomialFun_rmFirstOrderExp_zero, monomialFun_rmFirstOrderExp_succ, smul_eq_mul, mul_one]

/-- The image of `rmFirstOrderEncode m` is `TauCeti.reedMullerCode (ZMod 2) 1 m`. -/
theorem range_rmFirstOrderEncode (m : ℕ) :
    LinearMap.range (rmFirstOrderEncode m) = TauCeti.reedMullerCode (ZMod 2) 1 m := by
  let b := (TauCeti.reedMullerCodeBasis (ZMod 2) 1 m).reindex (rmFirstOrderIndexEquiv m).symm
  ext c; rw [LinearMap.mem_range]
  refine ⟨?_, fun hc ↦ ⟨b.equivFun ⟨c, hc⟩, ?_⟩⟩
  · rintro ⟨v, rfl⟩; rw [rmFirstOrderEncode_eq_basis_equivFun_symm]; exact (b.equivFun.symm v).2
  · rw [rmFirstOrderEncode_eq_basis_equivFun_symm]
    exact congrArg Subtype.val (b.equivFun.symm_apply_apply ⟨c, hc⟩)

/-- The first-order binary Reed–Muller encoder `rmFirstOrderEncode m` is injective. -/
theorem injective_rmFirstOrderEncode (m : ℕ) : Function.Injective (rmFirstOrderEncode m) := by
  let b := (TauCeti.reedMullerCodeBasis (ZMod 2) 1 m).reindex (rmFirstOrderIndexEquiv m).symm
  intro u v huv
  rw [rmFirstOrderEncode_eq_basis_equivFun_symm m u,
    rmFirstOrderEncode_eq_basis_equivFun_symm m v] at huv
  exact b.equivFun.symm.injective (Subtype.ext huv)

/-- Linear isomorphism `(Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] TauCeti.reedMullerCode (ZMod 2) 1 m`
induced by `rmFirstOrderEncode m`. -/
def rmFirstOrderEquiv (m : ℕ) :
    (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] TauCeti.reedMullerCode (ZMod 2) 1 m :=
  (LinearEquiv.ofInjective (rmFirstOrderEncode m) (injective_rmFirstOrderEncode m)).trans
    (LinearEquiv.ofEq _ _ (range_rmFirstOrderEncode m))

@[simp]
theorem coe_rmFirstOrderEquiv_apply (m : ℕ) (v : Fin (m + 1) → ZMod 2) :
    (rmFirstOrderEquiv m v : (Fin m → ZMod 2) → ZMod 2) = rmFirstOrderEncode m v := by rfl

/-- The first-order binary Reed–Muller code $\mathrm{RM}(1, m)$ has dimension $m + 1$ (Section 5,
line 523). -/
theorem finrank_reedMullerCode_one (m : ℕ) :
    Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) 1 m) = m + 1 := by
  rw [← (rmFirstOrderEquiv m).finrank_eq, Module.finrank_fin_fun]

/-- When $v \in \mathbb{F}_2^{m+1}$ is neither $0$ nor $(1, 0, \dots, 0)$, the encoded codeword
`rmFirstOrderEncode m v` is a non-constant affine function of Hamming weight $2^{m-1}$. -/
private lemma hammingNorm_rmFirstOrderEncode_eq {m : ℕ} (hm : 1 ≤ m)
    {v : Fin (m + 1) → ZMod 2} (hv0 : v ≠ 0) (hv1 : v ≠ Pi.single 0 1) :
    hammingNorm (rmFirstOrderEncode m v) = 2 ^ (m - 1) := by
  have hex : ∃ j₀ : Fin m, v j₀.succ = 1 := by
    by_contra hnone
    push Not at hnone
    have hsucc0 : ∀ j : Fin m, v j.succ = 0 := fun j ↦ by
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (v j.succ) with h0 | h1
      · exact h0
      · exact False.elim (hnone j h1)
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (v 0) with hv00 | hv01
    · exact hv0 (funext (Fin.cases hv00 hsucc0))
    · exact hv1 (funext (Fin.cases (by simp [hv01]) fun j ↦ by simp [hsucc0 j]))
  obtain ⟨j₀, hj₀⟩ := hex
  let flip : (Fin m → ZMod 2) → (Fin m → ZMod 2) := fun x ↦ x + Pi.single j₀ 1
  have hflip_inv : Function.Involutive flip := fun x ↦ by
    ext j
    simp only [flip, Pi.add_apply, add_assoc]
    have hpi : (Pi.single j₀ (1 : ZMod 2) : Fin m → ZMod 2) j +
        (Pi.single j₀ (1 : ZMod 2) : Fin m → ZMod 2) j = 0 := by
      rcases eq_or_ne j j₀ with rfl | hne <;> simp [Pi.single_apply, CharTwo.add_self_eq_zero]
    rw [hpi, add_zero]
  have hflip_val : ∀ x : Fin m → ZMod 2,
      rmFirstOrderEncode m v (flip x) = rmFirstOrderEncode m v x + 1 := fun x ↦ by
    simp only [rmFirstOrderEncode_apply, flip, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    have hsingle :
        (∑ j : Fin m, v j.succ * (Pi.single j₀ (1 : ZMod 2) : Fin m → ZMod 2) j) = 1 := by
      rw [Finset.sum_eq_single j₀
        (fun j _ hne ↦ by simp [Pi.single_eq_of_ne hne])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [hj₀]
    rw [hsingle]; ring
  set S₁ := Finset.univ.filter fun x : Fin m → ZMod 2 ↦ rmFirstOrderEncode m v x ≠ 0
  set S₀ := Finset.univ.filter fun x : Fin m → ZMod 2 ↦ rmFirstOrderEncode m v x = 0
  have hcard_eq : S₁.card = S₀.card := by
    refine Finset.card_bij (fun x _ ↦ flip x) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ hflip_inv.injective h) (fun y hy ↦ ?_)
    · rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hflip_val]
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (rmFirstOrderEncode m v x) with h0 | h1
      · exact False.elim (hx.2 h0)
      · rw [h1]; decide
    · refine ⟨flip y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hflip_inv y⟩
      rw [hflip_val, (Finset.mem_filter.mp hy).2, zero_add]
      decide
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m → ZMod 2))) (fun x ↦ rmFirstOrderEncode m v x = 0)
  have hwt_eq : hammingNorm (rmFirstOrderEncode m v) = S₁.card := rfl
  have huniv_card : (Finset.univ : Finset (Fin m → ZMod 2)).card = 2 * 2 ^ (m - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have hpart' : S₀.card + S₁.card = 2 * 2 ^ (m - 1) := by
    simpa only [S₀, S₁, ne_eq, huniv_card] using hpart
  omega

/-! ### 2. Concatenated RS–RM Code, Theorem 5, and Corollary 2 -/

/-- Symbol-wise inner RM$(1, m)$ concatenation map sending $\bm{s} \in F^N$ to
$(i, x) \mapsto \mathrm{RM}(1, m)(\Theta^{-1}(s_i))(x)$ (Section 5, lines 518–526). -/
def concatRSRMMap {F : Type*} [Field F] [Algebra (ZMod 2) F] {N m : ℕ}
    (Θ : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F) :
    (Fin N → F) →ₗ[ZMod 2] (Fin N × (Fin m → ZMod 2) → ZMod 2) where
  toFun s p := rmFirstOrderEncode m (Θ.symm (s p.1)) p.2
  map_add' s₁ s₂ := by ext p; rw [Pi.add_apply, map_add, map_add, Pi.add_apply, Pi.add_apply]
  map_smul' c s := by
    ext p; rw [Pi.smul_apply, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, RingHom.id_apply]

@[simp]
theorem concatRSRMMap_apply {F : Type*} [Field F] [Algebra (ZMod 2) F] {N m : ℕ}
    (Θ : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F) (s : Fin N → F)
    (p : Fin N × (Fin m → ZMod 2)) :
    concatRSRMMap Θ s p = rmFirstOrderEncode m (Θ.symm (s p.1)) p.2 := by rfl

/-- `concatRSRMMap Θ` is injective. -/
theorem injective_concatRSRMMap {F : Type*} [Field F] [Algebra (ZMod 2) F] {N m : ℕ}
    (Θ : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F) :
    Function.Injective (concatRSRMMap (N := N) Θ) := fun _ _ h ↦
  funext fun i ↦
    Θ.symm.injective (injective_rmFirstOrderEncode m (funext fun x ↦ congrFun h (i, x)))

/-- The concatenated RS–RM binary linear code $\mathcal{C}_{\mathrm{con}}(N, K, m)$ (Section 5,
line 526 and Fig. `rsrmv2.pdf`). -/
def concatRSRMCode {F : Type*} [Field F] [Algebra (ZMod 2) F] {N m : ℕ}
    (Θ : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F) (α : Fin N → F) (K : ℕ) :
    TauCeti.LinearCode (ZMod 2) (Fin N × (Fin m → ZMod 2)) :=
  ((TauCeti.reedSolomonCode α K).restrictScalars (ZMod 2)).map (concatRSRMMap Θ)

theorem concatRSRMCode_def {F : Type*} [Field F] [Algebra (ZMod 2) F] {N m : ℕ}
    (Θ : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F) (α : Fin N → F) (K : ℕ) :
    concatRSRMCode Θ α K =
      ((TauCeti.reedSolomonCode α K).restrictScalars (ZMod 2)).map (concatRSRMMap Θ) := by rfl

/-- Block length $|\mathrm{Fin}\,N \times \mathbb{F}_2^m| = N 2^m$ (Theorem 5). -/
theorem card_concatRSRMIndex (N m : ℕ) :
    Fintype.card (Fin N × (Fin m → ZMod 2)) = N * 2 ^ m := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- **Theorem 5 (`thm:rmrs`, dimension)**: when $\alpha : \mathrm{Fin}\,N \to F$ is injective and
$K \le N$, $\mathcal{C}_{\mathrm{con}}(N, K, m)$ has $\mathbb{F}_2$-dimension $K(m + 1)$. -/
theorem finrank_concatRSRMCode {F : Type*} [Field F] [Algebra (ZMod 2) F] {N m : ℕ}
    (Θ : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F) {α : Fin N → F} (hα : Function.Injective α)
    {K : ℕ} (hKN : K ≤ N) :
    Module.finrank (ZMod 2) (concatRSRMCode Θ α K) = K * (m + 1) := by
  have : Module.Finite (ZMod 2) F := Module.Finite.equiv Θ
  have hmap :=
    (Submodule.equivMapOfInjective (concatRSRMMap Θ) (injective_concatRSRMMap Θ)
      ((TauCeti.reedSolomonCode α K).restrictScalars (ZMod 2))).symm.finrank_eq
  rw [concatRSRMCode, hmap]
  change Module.finrank (ZMod 2) (TauCeti.reedSolomonCode α K) = K * (m + 1)
  have hKN' : K ≤ Fintype.card (Fin N) := by simpa using hKN
  rw [← Module.finrank_mul_finrank (ZMod 2) F (TauCeti.reedSolomonCode α K),
    TauCeti.finrank_reedSolomonCode hα hKN', ← Θ.finrank_eq, Module.finrank_fin_fun, mul_comm]

/-- Exact blockwise Hamming-weight decomposition of `concatRSRMMap Θ s`. -/
theorem hammingNorm_concatRSRMMap {F : Type*} [Field F] [Algebra (ZMod 2) F] {N m : ℕ}
    (Θ : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F) (s : Fin N → F) :
    hammingNorm (concatRSRMMap Θ s) =
      ∑ i : Fin N, hammingNorm (rmFirstOrderEncode m (Θ.symm (s i))) := by
  simp only [hammingNorm, Finset.card_filter]; rw [Fintype.sum_prod_type]; rfl

/-- **Theorem 5 (symbol-to-block weight inequality, line 550)**: for $1 \le m$ and any
$\bm{s} \in F^N$, $\mathrm{wt}(\bm{c}) \ge \mathrm{wt}(\bm{s})\,2^{m-1}$. -/
theorem hammingNorm_concatRSRMMap_ge {F : Type*} [Field F] [DecidableEq F] [Algebra (ZMod 2) F]
    {N m : ℕ} (Θ : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F) (hm : 1 ≤ m) (s : Fin N → F) :
    hammingNorm s * 2 ^ (m - 1) ≤ hammingNorm (concatRSRMMap Θ s) := by
  rw [hammingNorm_concatRSRMMap]
  have hsum_s : hammingNorm s * 2 ^ (m - 1) =
      ∑ i : Fin N, if s i ≠ 0 then 2 ^ (m - 1) else 0 := by
    simp only [hammingNorm, Finset.card_filter, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hsum_s]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hsi
  · have hv0 : Θ.symm (s i) ≠ 0 := fun h ↦ hsi (Θ.symm.injective (by simpa using h))
    have hc0 : rmFirstOrderEncode m (Θ.symm (s i)) ≠ 0 :=
      fun h ↦ hv0 (injective_rmFirstOrderEncode m (by simpa using h))
    have hmem : rmFirstOrderEncode m (Θ.symm (s i)) ∈ TauCeti.reedMullerCode (ZMod 2) 1 m := by
      rw [← range_rmFirstOrderEncode]; exact ⟨Θ.symm (s i), rfl⟩
    exact TauCeti.le_hammingNorm_of_mem_reedMullerCode_zmod_two (r := 1) hm hmem hc0
  · exact Nat.zero_le _

/-- **Theorem 5 (codeword weight lower bound, eq. (21))**: every nonzero codeword
$c \in \mathcal{C}_{\mathrm{con}}(N, K, m)$ ($1 \le K \le N$, $1 \le m$, $\alpha$ injective) has
Hamming weight at least $(N - K + 1) 2^{m-1}$. -/
theorem le_hammingNorm_of_mem_concatRSRMCode {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {N m : ℕ} (Θ : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F) {α : Fin N → F}
    (hα : Function.Injective α) {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N) (hm : 1 ≤ m)
    {c : Fin N × (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ concatRSRMCode Θ α K) (hc0 : c ≠ 0) :
    (N - K + 1) * 2 ^ (m - 1) ≤ hammingNorm c := by
  classical
  rcases Submodule.mem_map.mp hc with ⟨s, hs, rfl⟩
  have hs0 : s ≠ 0 := fun h ↦ hc0 (by simp [h])
  have hs_rs : s ∈ TauCeti.reedSolomonCode α K := hs
  rw [TauCeti.reedSolomonCode_def, TauCeti.grsCode_def, LinearMap.mem_range] at hs_rs
  rcases hs_rs with ⟨f, rfl⟩
  have hf0 : f ≠ 0 := fun h ↦ hs0 (by simp [h])
  have hwt_s : N - K + 1 ≤ hammingNorm (TauCeti.grsEvalLinearMap α 1 K f) := by
    simpa using TauCeti.card_sub_add_one_le_hammingNorm_grsEvalLinearMap hα 1 hK1
      (by simpa using hKN) hf0
  exact (Nat.mul_le_mul_right (2 ^ (m - 1)) hwt_s).trans (hammingNorm_concatRSRMMap_ge Θ hm _)

/-- **Theorem 5 (`thm:rmrs`, minimum Hamming distance lower bound, eq. (21))**: for $1 \le K \le N$,
$1 \le m$, and injective evaluation locus $\alpha : \mathrm{Fin}\,N \to F$,
$d_{\min}(\mathcal{C}_{\mathrm{con}}(N, K, m)) \ge (N - K + 1) 2^{m-1}$. -/
theorem thm_rmrs_minDist_ge {F : Type*} [Field F] [Algebra (ZMod 2) F] {N m : ℕ}
    (Θ : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F) {α : Fin N → F} (hα : Function.Injective α)
    {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N) (hm : 1 ≤ m) :
    (N - K + 1) * 2 ^ (m - 1) ≤
      Set.hammingMinDist
        (concatRSRMCode Θ α K : Set (Fin N × (Fin m → ZMod 2) → ZMod 2)) := by
  have hne : concatRSRMCode Θ α K ≠ ⊥ := fun hbot ↦ by
    have hdim := finrank_concatRSRMCode Θ hα hKN
    rw [hbot, finrank_bot] at hdim
    have : 0 < K * (m + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hne_add : (concatRSRMCode Θ α K).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  have hlb : (N - K + 1) * 2 ^ (m - 1) ≤
      ((concatRSRMCode Θ α K).toAddSubgroup :
        Set (Fin N × (Fin m → ZMod 2) → ZMod 2)).hammingMinDist := by
    rw [Set.le_hammingMinDist_iff_hammingNorm hne_add]
    exact fun c hc hc0 ↦ le_hammingNorm_of_mem_concatRSRMCode Θ hα hK1 hKN hm hc hc0
  simpa only [Submodule.coe_toAddSubgroup] using hlb

/-- Exact minimum distance equality for $\mathcal{C}_{\mathrm{con}}(N, K, m)$ (used in Appendix A,
lines 719–723): whenever $1 \le K \le N$, $1 \le m$, $\alpha$ is injective, and
$N - K + 1 < |F| - 1$ (in particular whenever $N \le 2^m$ over $F = \mathbb{F}_{2^{m+1}}$),
some minimum-weight RS codeword scales out of the single $\Theta(1, 0, \dots, 0)$ direction,
achieving $d_{\min}(\mathcal{C}_{\mathrm{con}}(N, K, m)) = (N - K + 1) 2^{m-1}$. -/
theorem hammingMinDist_concatRSRMCode_eq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {N m : ℕ} (Θ : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F) {α : Fin N → F}
    (hα : Function.Injective α) {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N) (hm : 1 ≤ m)
    (hF : N - K + 1 < Fintype.card F - 1) :
    Set.hammingMinDist (concatRSRMCode Θ α K : Set (Fin N × (Fin m → ZMod 2) → ZMod 2)) =
      (N - K + 1) * 2 ^ (m - 1) := by
  classical
  have hge := thm_rmrs_minDist_ge Θ hα hK1 hKN hm
  refine le_antisymm ?_ hge
  have hKN' : K ≤ Fintype.card (Fin N) := by simpa using hKN
  have hrs_ne : TauCeti.reedSolomonCode α K ≠ ⊥ := by
    intro hbot
    have hdim := TauCeti.finrank_reedSolomonCode hα hKN'
    rw [hbot, finrank_bot] at hdim
    omega
  obtain ⟨v₀, hv₀, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrs_ne
  have hne_set : {d | ∃ x ∈ (TauCeti.reedSolomonCode α K : Set (Fin N → F)),
      ∃ y ∈ (TauCeti.reedSolomonCode α K : Set (Fin N → F)),
        x ≠ y ∧ hammingDist x y = d}.Nonempty :=
    ⟨hammingDist 0 v₀, 0, (TauCeti.reedSolomonCode α K).zero_mem, v₀, hv₀, hv₀_ne.symm, rfl⟩
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Nat.sInf_mem hne_set
  set s := x - y
  have hs_mem : s ∈ TauCeti.reedSolomonCode α K := (TauCeti.reedSolomonCode α K).sub_mem hx hy
  have hs_wt : hammingNorm s = N - K + 1 := by
    have hd_sub : hammingDist x y = hammingNorm s := by
      simp only [hammingDist, hammingNorm]
      refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
      dsimp only [s]
      rw [Pi.sub_apply, sub_ne_zero]
    have hrs_min := TauCeti.hammingMinDist_reedSolomonCode hα hK1 hKN'
    rw [Set.hammingMinDist_def] at hrs_min
    rw [← hd_sub, hdist, hrs_min, Fintype.card_fin]
  let e₁ : F := Θ (Pi.single 0 1)
  let supp : Finset (Fin N) := Finset.univ.filter fun i ↦ s i ≠ 0
  let bad : Finset F := supp.image fun i ↦ e₁ * (s i)⁻¹
  have hbad_lt : bad.card < ((Finset.univ : Finset F).erase 0).card := by
    have hcard_supp : supp.card = N - K + 1 := hs_wt
    have herase : ((Finset.univ : Finset F).erase 0).card = Fintype.card F - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    calc bad.card ≤ supp.card := Finset.card_image_le
      _ = N - K + 1 := hcard_supp
      _ < Fintype.card F - 1 := hF
      _ = ((Finset.univ : Finset F).erase 0).card := herase.symm
  have hex_good : ∃ c ∈ (Finset.univ : Finset F).erase 0, c ∉ bad := by
    by_contra hnone
    push Not at hnone
    have hsub : (Finset.univ : Finset F).erase 0 ⊆ bad := fun c hc ↦ hnone c hc
    exact (Finset.card_le_card hsub).not_gt hbad_lt
  obtain ⟨c, hc_mem, hc_not_bad⟩ := hex_good
  have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc_mem).1
  set cs := c • s
  have hcs_mem : cs ∈ TauCeti.reedSolomonCode α K :=
    (TauCeti.reedSolomonCode α K).smul_mem c hs_mem
  have hcs_concat : concatRSRMMap Θ cs ∈ concatRSRMCode Θ α K :=
    Submodule.mem_map_of_mem hcs_mem
  have hcs_ne0 : concatRSRMMap Θ cs ≠ 0 := by
    intro h0
    have hcs0 : cs = 0 := injective_concatRSRMMap Θ (by simpa using h0)
    have hwt0 : hammingNorm cs = 0 := by rw [hcs0]; simp
    have hwt_cs : hammingNorm cs = N - K + 1 := by
      rw [← hs_wt]
      simp only [hammingNorm, cs, Pi.smul_apply, smul_eq_mul]
      exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ mul_ne_zero_iff_left hc0)
    omega
  have hnorm_cs : hammingNorm (concatRSRMMap Θ cs) = (N - K + 1) * 2 ^ (m - 1) := by
    rw [hammingNorm_concatRSRMMap]
    have hblock : ∀ i : Fin N,
        hammingNorm (rmFirstOrderEncode m (Θ.symm (cs i))) =
          if s i ≠ 0 then 2 ^ (m - 1) else 0 := fun i ↦ by
      split_ifs with hsi
      · have hcsi0 : cs i ≠ 0 := mul_ne_zero hc0 hsi
        have hcsi_ne_e1 : cs i ≠ e₁ := fun heq ↦ hc_not_bad <|
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩, by
            dsimp only [cs, Pi.smul_apply, smul_eq_mul] at heq
            calc e₁ * (s i)⁻¹ = (c * s i) * (s i)⁻¹ := by rw [heq]
              _ = c := mul_inv_cancel_right₀ hsi c⟩
        have hv0 : Θ.symm (cs i) ≠ 0 := fun h ↦ hcsi0 (Θ.symm.injective (by simpa using h))
        have hv1 : Θ.symm (cs i) ≠ Pi.single 0 1 := fun h ↦
          hcsi_ne_e1 (Θ.symm.injective (by simpa [e₁] using h))
        exact hammingNorm_rmFirstOrderEncode_eq hm hv0 hv1
      · push Not at hsi
        simp [cs, hsi]
    rw [Finset.sum_congr rfl fun i _ ↦ hblock i, ← hs_wt]
    simp only [hammingNorm, Finset.card_filter, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have hle_dist :
      Set.hammingMinDist (concatRSRMCode Θ α K : Set (Fin N × (Fin m → ZMod 2) → ZMod 2)) ≤
        hammingDist 0 (concatRSRMMap Θ cs) := by
    rw [Set.hammingMinDist_def]
    exact Nat.sInf_le ⟨0, (concatRSRMCode Θ α K).zero_mem, concatRSRMMap Θ cs, hcs_concat,
      hcs_ne0.symm, rfl⟩
  have hdist0 : hammingDist 0 (concatRSRMMap Θ cs) = hammingNorm (concatRSRMMap Θ cs) := by
    simp only [hammingDist, hammingNorm]
    refine congrArg Finset.card (Finset.filter_congr fun p _ ↦ ?_)
    rw [Pi.zero_apply, ne_comm]
  linarith

/-- Outer Reed–Solomon code rate $R_{\mathrm{RS}} = K / N$ (Corollary 2). -/
def rsRate (N K : ℕ) : ℝ := (K : ℝ) / (N : ℝ)

theorem rsRate_def (N K : ℕ) : rsRate N K = (K : ℝ) / (N : ℝ) := by rfl

/-- Concatenated RS–RM code rate $R_{\mathrm{con}} = \frac{K(m+1)}{N 2^m}$ (Corollary 2). -/
def concatRate (N K m : ℕ) : ℝ := ((K * (m + 1) : ℕ) : ℝ) / ((N * 2 ^ m : ℕ) : ℝ)

theorem concatRate_def (N K m : ℕ) :
    concatRate N K m = ((K * (m + 1) : ℕ) : ℝ) / ((N * 2 ^ m : ℕ) : ℝ) := by rfl

/-- Relative minimum Hamming distance
$\delta_{\mathrm{con}} = \frac{d_{\min}(\mathcal{C}_{\mathrm{con}}(N, K, m))}{N 2^m}$
(Corollary 2). -/
def concatRelDist {F : Type*} [Field F] [Algebra (ZMod 2) F] {N m : ℕ}
    (Θ : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F) (α : Fin N → F) (K : ℕ) : ℝ :=
  (Set.hammingMinDist
    (concatRSRMCode Θ α K : Set (Fin N × (Fin m → ZMod 2) → ZMod 2)) : ℝ) /
    ((N * 2 ^ m : ℕ) : ℝ)

theorem concatRelDist_def {F : Type*} [Field F] [Algebra (ZMod 2) F] {N m : ℕ}
    (Θ : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F) (α : Fin N → F) (K : ℕ) :
    concatRelDist Θ α K =
      (Set.hammingMinDist
        (concatRSRMCode Θ α K : Set (Fin N × (Fin m → ZMod 2) → ZMod 2)) : ℝ) /
        ((N * 2 ^ m : ℕ) : ℝ) := by rfl

/-- **Corollary 2, eq. (22)**: $R_{\mathrm{con}} = R_{\mathrm{RS}} \frac{m + 1}{2^m}$. -/
theorem cor_concatRate_eq (N K m : ℕ) :
    concatRate N K m = rsRate N K * (((m + 1 : ℕ) : ℝ) / (2 ^ m : ℝ)) := by
  simp only [concatRate, rsRate, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring

/-- **Corollary 2, eq. (23)**: for injective $\alpha$, $1 \le K \le N$, and $1 \le m$,
$\delta_{\mathrm{con}} \ge \frac{N - K + 1}{2 N} \ge \frac{1 - R_{\mathrm{RS}}}{2}$. -/
theorem cor_concatRelDist_ge {F : Type*} [Field F] [Algebra (ZMod 2) F] {N m : ℕ}
    (Θ : (Fin (m + 1) → ZMod 2) ≃ₗ[ZMod 2] F) {α : Fin N → F} (hα : Function.Injective α)
    {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N) (hm : 1 ≤ m) :
    ((N : ℝ) - (K : ℝ) + 1) / (2 * (N : ℝ)) ≤ concatRelDist Θ α K ∧
      (1 - rsRate N K) / 2 ≤ concatRelDist Θ α K := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_eq : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have hmin : (((N - K + 1) * 2 ^ (m - 1) : ℕ) : ℝ) ≤
      (Set.hammingMinDist
        (concatRSRMCode Θ α K : Set (Fin N × (Fin m → ZMod 2) → ZMod 2)) : ℝ) :=
    Nat.cast_le.mpr (thm_rmrs_minDist_ge Θ hα hK1 hKN hm)
  have h1 : ((N : ℝ) - (K : ℝ) + 1) / (2 * (N : ℝ)) ≤ concatRelDist Θ α K := by
    rw [concatRelDist]
    have hdenom_pos : (0 : ℝ) < ((N * 2 ^ m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by positivity))
    refine le_trans ?_ (div_le_div_of_nonneg_right hmin hdenom_pos.le)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hKN, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow_eq]
    have hpow_ne : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
    apply le_of_eq; field_simp
  refine ⟨h1, le_trans ?_ h1⟩
  rw [rsRate]
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hsub : (1 - (K : ℝ) / (N : ℝ)) / 2 = ((N : ℝ) - (K : ℝ)) / (2 * (N : ℝ)) := by field_simp
  rw [hsub]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-! ### 3. Concrete Non-Vacuity Witness over $\mathbb{F}_4$ (`GaloisField 2 2`) -/

/-- Concrete non-vacuity witness for Theorem 5 and Corollary 2: at $m = 1$, $N = 4$, $K = 2$ over
$F = \mathbb{F}_4$ (`GaloisField 2 2`), the concatenated RS–RM code is a binary $[8, 4]$ linear
code with minimum Hamming distance at least $3$ and relative distance at least
$\frac{3}{8} \ge \frac{1 - R_{\mathrm{RS}}}{2} = \frac{1}{4}$. -/
theorem nonvacuity_concatRSRMCode_gf4 :
    ∃ (Θ : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 2)
      (α : Fin 4 → GaloisField 2 2),
      Function.Injective α ∧
      Module.finrank (ZMod 2) (concatRSRMCode Θ α 2) = 4 ∧
      3 ≤ Set.hammingMinDist
        (concatRSRMCode Θ α 2 : Set (Fin 4 × (Fin 1 → ZMod 2) → ZMod 2)) ∧
      (1 - rsRate 4 2) / 2 ≤ concatRelDist Θ α 2 := by
  have hdim : Module.finrank (ZMod 2) (GaloisField 2 2) = 1 + 1 :=
    GaloisField.finrank 2 (by decide)
  let Θ : (Fin (1 + 1) → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 2 := coordEquivOfFinrank hdim
  have hcard : Fintype.card (Fin 2 → ZMod 2) = 4 := by decide
  let eFin : Fin 4 ≃ (Fin 2 → ZMod 2) := (Fintype.equivFinOfCardEq hcard).symm
  let α : Fin 4 → GaloisField 2 2 := Θ ∘ eFin
  have hα : Function.Injective α := Θ.injective.comp eFin.injective
  refine ⟨Θ, α, hα, ?_, ?_, ?_⟩
  · simpa using finrank_concatRSRMCode Θ hα (K := 2) (by omega)
  · simpa using thm_rmrs_minDist_ge Θ hα (K := 2) (by omega) (by omega) (by omega)
  · exact (cor_concatRelDist_ge Θ hα (K := 2) (by omega) (by omega) (by omega)).2

end Papers.arxiv_2408_09287
