module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Itay Londner, Máté Matolcsi,
   Gábor Somlai, "A lonely weak tile", arXiv:2410.04948v2, https://arxiv.org/abs/2410.04948v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2410_04948.ShiftedProduct
public import Papers.arxiv_2410_04948.SpectralNonTile
public import Papers.arxiv_2410_04948.NonSpectralTile
import Mathlib.LinearAlgebra.Basis.Basic
import Papers.arxiv_2410_04948.CyclotomicLinearIndependence

/-!
# Fourier Zero Analysis of the Shifted Product Set $P_t$

This module formalizes Section 3 (`main.tex:256–344`) of Kiss, Londner, Matolcsi, and Somlai,
*A lonely weak tile* (`arXiv:2410.04948`):

1. **Product Group $E = G \times H$ and Dual Identification** (`main.tex:218, 272–274`):
   - `GroupE`, `charE`, and `charEEquiv` identifying $E = (\mathbb{Z}_6^5 \times \mathbb{Z}_q)
     \times \mathbb{Z}_p^4$ with its Pontryagin dual $\hat{E}$.
2. **Basis Shift Map $t$ and Shifted Product $P_t$** (`\label{t1}`, `main.tex:256–262`):
   - `basisShiftMap` mapping $(0_{G_1}, k) \mapsto v_k$ for $1 \le k \le 4$ and $0_H$ elsewhere.
   - `lonelySet` $P_t \subseteq G \times H$ of cardinality $6^4 q (2p)$, together with nonemptiness,
     non-tiling (`not_isTile_lonelySet`), positive-definite weak tiling
     (`pdTilesWeakly_lonelySet`), and weak complement tiling (`weaklyTilesComplement_lonelySet`).
3. **Explicit Fourier Transform Formula** (`main.tex:277–284`):
   - `fourierTransform_lonelySet_eq`, `fourierTransform_lonelySet_eq_zero_of_B_zero`, and
     `fourierTransform_lonelySet_rho_zero`.
4. **Non-Vanishing Lemma** (Lemma 3.4, `\label{qn0}`, `main.tex:286–344`):
   - `fourierTransform_lonelySet_ne_zero`: for primes $p > 3$ and $q > 6p^4$ and any basis
     $v_1, v_2, v_3, v_4$ of $\mathbb{Z}_p^4$, if $\hat{1}_B(\rho) \ne 0$, $\rho \ne 0$, and
     $\gamma_2 \ne 0$, then $\hat{1}_{P_t}(\gamma_1, \gamma_2, \rho) \ne 0$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2410_04948

/-! ### 1. Product Group $E = G \times H$ and Dual Characters -/

/-- The finite abelian product group $E = G \times H = (\mathbb{Z}_6^5 \times \mathbb{Z}_q)
\times \mathbb{Z}_p^4$. -/
abbrev GroupE (p q : ℕ) : Type := GroupG q × GroupH p

/-- Frequency-indexed additive character on $E = G \times H$ given by
$(\gamma, \rho)(u, v) = \gamma(u)\rho(v)$. -/
noncomputable def charE (p q : ℕ) [NeZero p] [NeZero q] (γ : GroupG q) (ρ : GroupH p) :
    AddChar (GroupE p q) ℂ :=
  prodAddChar (charG q γ.1 γ.2) (charH p ρ)

theorem charE_def (p q : ℕ) [NeZero p] [NeZero q] (γ : GroupG q) (ρ : GroupH p) :
    charE p q γ ρ = prodAddChar (charG q γ.1 γ.2) (charH p ρ) := by rfl

@[simp]
theorem charE_apply (p q : ℕ) [NeZero p] [NeZero q] (γ : GroupG q) (ρ : GroupH p)
    (z : GroupE p q) :
    charE p q γ ρ z = charG q γ.1 γ.2 z.1 * charH p ρ z.2 := by
  rw [charE_def, prodAddChar_apply]

@[simp]
theorem charE_zero (p q : ℕ) [NeZero p] [NeZero q] :
    charE p q 0 0 = 0 := by
  ext ⟨u, v⟩
  simp

theorem charE_add (p q : ℕ) [NeZero p] [NeZero q] (γ γ' : GroupG q) (ρ ρ' : GroupH p) :
    charE p q (γ + γ') (ρ + ρ') = charE p q γ ρ + charE p q γ' ρ' := by
  ext ⟨u, v⟩
  simp only [charE_apply, Prod.fst_add, Prod.snd_add, charG_add, charH_add, AddChar.add_apply]
  ring

theorem charE_neg (p q : ℕ) [NeZero p] [NeZero q] (γ : GroupG q) (ρ : GroupH p) :
    charE p q (-γ) (-ρ) = -charE p q γ ρ := by
  ext ⟨u, v⟩
  simp only [charE_apply, Prod.fst_neg, Prod.snd_neg, charG_neg, charH_neg, AddChar.neg_apply]

theorem charE_sub (p q : ℕ) [NeZero p] [NeZero q] (γ γ' : GroupG q) (ρ ρ' : GroupH p) :
    charE p q (γ - γ') (ρ - ρ') = charE p q γ ρ - charE p q γ' ρ' := by
  rw [sub_eq_add_neg, sub_eq_add_neg, charE_add, charE_neg, ← sub_eq_add_neg]

/-- Canonical Pontryagin self-duality isomorphism $E \simeq_+ \hat{E}$. -/
noncomputable def charEEquiv (p q : ℕ) [NeZero p] [NeZero q] :
    GroupE p q ≃+ AddChar (GroupE p q) ℂ where
  toFun x := charE p q x.1 x.2
  invFun ψ := ((charGEquiv q).symm (fstAddChar ψ), (charHEquiv p).symm (sndAddChar ψ))
  left_inv := fun ⟨γ, ρ⟩ ↦ by
    have h1 : fstAddChar (charE p q γ ρ) = charG q γ.1 γ.2 := by
      ext u; simp
    have h2 : sndAddChar (charE p q γ ρ) = charH p ρ := by
      ext v; simp
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [h1, ← charGEquiv_apply]
      exact (charGEquiv q).symm_apply_apply γ
    · dsimp only
      rw [h2, ← charHEquiv_apply]
      exact (charHEquiv p).symm_apply_apply ρ
  right_inv ψ := by
    ext ⟨u, v⟩
    have hsplit : (u, v) = (u, 0) + (0, v) := by ext <;> simp
    have h1 : charG q ((charGEquiv q).symm (fstAddChar ψ)).1
        ((charGEquiv q).symm (fstAddChar ψ)).2 = fstAddChar ψ := by
      rw [← charGEquiv_apply]
      exact (charGEquiv q).apply_symm_apply (fstAddChar ψ)
    have h2 : charH p ((charHEquiv p).symm (sndAddChar ψ)) = sndAddChar ψ := by
      rw [← charHEquiv_apply]
      exact (charHEquiv p).apply_symm_apply (sndAddChar ψ)
    rw [charE_apply, h1, h2, fstAddChar_apply, sndAddChar_apply, ← AddChar.map_add_eq_mul, ← hsplit]
  map_add' := fun ⟨γ, ρ⟩ ⟨γ', ρ'⟩ ↦ charE_add p q γ γ' ρ ρ'

theorem charEEquiv_def (p q : ℕ) [NeZero p] [NeZero q] :
    (charEEquiv p q : GroupE p q → AddChar (GroupE p q) ℂ) = fun x ↦ charE p q x.1 x.2 := by rfl

@[simp]
theorem charEEquiv_apply (p q : ℕ) [NeZero p] [NeZero q] (x : GroupE p q) :
    charEEquiv p q x = charE p q x.1 x.2 := by rfl

theorem charE_injective (p q : ℕ) [NeZero p] [NeZero q] :
    Function.Injective (fun x : GroupE p q ↦ charE p q x.1 x.2) :=
  (charEEquiv p q).injective

theorem charE_surjective (p q : ℕ) [NeZero p] [NeZero q] :
    Function.Surjective (fun x : GroupE p q ↦ charE p q x.1 x.2) :=
  (charEEquiv p q).surjective

/-! ### 2. Basis Shift Map $t$ and Shifted Product Set $P_t$ -/

/-- The shift map $t : G \to H$ sending $(0_{G_1}, k) \mapsto v_{k-1}$ for $1 \le k \le 4$
and all other elements of $G$ to $0_H$. -/
def basisShiftMap (p q : ℕ) (v : Fin 4 → GroupH p) (g : GroupG q) : GroupH p :=
  if g.1 = 0 then
    if h : 1 ≤ g.2.val ∧ g.2.val ≤ 4 then v ⟨g.2.val - 1, by omega⟩ else 0
  else 0

theorem basisShiftMap_def (p q : ℕ) (v : Fin 4 → GroupH p) :
    basisShiftMap p q v = fun g : GroupG q ↦
      if g.1 = 0 then
        if h : 1 ≤ g.2.val ∧ g.2.val ≤ 4 then v ⟨g.2.val - 1, by omega⟩ else 0
      else 0 := by rfl

theorem basisShiftMap_basePointA_succ {p q : ℕ} (hq5 : 5 ≤ q) (v : Fin 4 → GroupH p)
    (i : Fin 4) :
    basisShiftMap p q v (basePointA q ((i.1 + 1 : ℕ) : ZMod q)) = v i := by
  have hlt : i.1 + 1 < q := by omega
  have hval : ((i.1 + 1 : ℕ) : ZMod q).val = i.1 + 1 := ZMod.val_natCast_of_lt hlt
  rw [basisShiftMap_def, basePointA_def]
  dsimp only
  split_ifs with h1 h2
  · congr 1
    ext
    dsimp only
    omega
  · exfalso; exact h2 ⟨by omega, by omega⟩
  · exfalso; exact h1 rfl

theorem basisShiftMap_eq_zero_of_not_basePoint {p q : ℕ} [NeZero q] (v : Fin 4 → GroupH p)
    {g : GroupG q} (hg : ∀ i : Fin 4, g ≠ basePointA q ((i.1 + 1 : ℕ) : ZMod q)) :
    basisShiftMap p q v g = 0 := by
  rw [basisShiftMap_def]
  dsimp only
  split_ifs with h1 h2
  · exfalso
    let i : Fin 4 := ⟨g.2.val - 1, by omega⟩
    apply hg i
    rw [basePointA_def]
    refine Prod.ext h1 ?_
    have hadd : i.1 + 1 = g.2.val := by
      change g.2.val - 1 + 1 = g.2.val
      omega
    rw [hadd, ZMod.natCast_zmod_val]
  · rfl
  · rfl

/-- The shifted product set $P_t \subseteq E = G \times H$ built from the Kolountzakis–Matolcsi
non-spectral tile $A$, the Ferguson–Sothanaphan spectral non-tile $B$, and the basis shift map
$t$. -/
noncomputable def lonelySet (p q : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (v : Fin 4 → GroupH p) :
    Set (GroupE p q) :=
  shiftedProduct (kolountzakisMatolcsiA q) (fergusonSothanaphanB p hp2) (basisShiftMap p q v)

theorem lonelySet_def (p q : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (v : Fin 4 → GroupH p) :
    lonelySet p q hp2 v =
      shiftedProduct (kolountzakisMatolcsiA q) (fergusonSothanaphanB p hp2)
        (basisShiftMap p q v) := by rfl

theorem ncard_lonelySet (p q : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) [NeZero q] (v : Fin 4 → GroupH p) :
    (lonelySet p q hp2 v).ncard = 6 ^ 4 * q * (2 * p) := by
  rw [lonelySet_def, ncard_shiftedProduct, ncard_kolountzakisMatolcsiA q,
    ncard_fergusonSothanaphanB p hp2]

theorem nonempty_lonelySet (p q : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (v : Fin 4 → GroupH p) :
    (lonelySet p q hp2 v).Nonempty :=
  Nonempty.shiftedProduct (nonempty_kolountzakisMatolcsiA q) (fergusonSothanaphanB_nonempty p hp2) _

theorem not_isTile_lonelySet (p q : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) [NeZero q]
    (v : Fin 4 → GroupH p) :
    ¬ IsTile (lonelySet p q hp2 v) :=
  not_isTile_shiftedProduct (fergusonSothanaphanB_nonempty p hp2)
    (not_isTile_fergusonSothanaphanB p hp2) _

theorem pdTilesWeakly_lonelySet (p q : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) [NeZero q]
    (v : Fin 4 → GroupH p) :
    PdTilesWeakly (lonelySet p q hp2 v) :=
  pdTilesWeakly_shiftedProduct (pdTilesWeakly_kolountzakisMatolcsiA q)
    (pdTilesWeakly_fergusonSothanaphanB p hp2) _

theorem weaklyTilesComplement_lonelySet (p q : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) [NeZero q]
    (v : Fin 4 → GroupH p) :
    WeaklyTilesComplement (lonelySet p q hp2 v) :=
  (pdTilesWeakly_lonelySet p q hp2 v).weaklyTilesComplement

/-! ### 3. Explicit Fourier Transform Formula for $P_t$ -/

private theorem basePointA_succ_injective {q : ℕ} (hq5 : 5 ≤ q) :
    Function.Injective (fun i : Fin 4 ↦ basePointA q ((i.1 + 1 : ℕ) : ZMod q)) := by
  intro i j hij
  have h2 : ((i.1 + 1 : ℕ) : ZMod q) = ((j.1 + 1 : ℕ) : ZMod q) := by
    simpa [basePointA_def] using congrArg Prod.snd hij
  have hval := congrArg ZMod.val h2
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  ext
  omega

/-- Explicit formula for the Fourier transform of $1_{P_t}$ in terms of $\hat{1}_B$, $\hat{1}_A$,
and the four shifted points $a_k = (0_{G_1}, k)$ ($1 \le k \le 4$). -/
theorem fourierTransform_lonelySet_eq {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) [NeZero q]
    (hq5 : 5 ≤ q) (v : Fin 4 → GroupH p) (γ₁ : GroupG1) (γ₂ : GroupG2 q) (ρ : GroupH p) :
    fourierTransform (setIndicator (lonelySet p q hp2 v)) (charE p q (γ₁, γ₂) ρ) =
      fourierTransform (setIndicator (fergusonSothanaphanB p hp2)) (charH p ρ) *
        (fourierTransform (setIndicator (kolountzakisMatolcsiA q)) (charG q γ₁ γ₂) -
          ∑ i : Fin 4, charG q γ₁ γ₂ (basePointA q ((i.1 + 1 : ℕ) : ZMod q)) *
            (1 - charH p ρ (v i))) := by
  classical
  rw [lonelySet_def, charE_def, fourierTransform_shiftedProduct]
  congr 1
  rw [fourierTransform_setIndicator_apply]
  have hdiff :
      (∑ a ∈ Finset.univ.filter (· ∈ kolountzakisMatolcsiA q), charG q γ₁ γ₂ a) -
        (∑ a ∈ Finset.univ.filter (· ∈ kolountzakisMatolcsiA q),
          charG q γ₁ γ₂ a * charH p ρ (basisShiftMap p q v a)) =
        ∑ i : Fin 4, charG q γ₁ γ₂ (basePointA q ((i.1 + 1 : ℕ) : ZMod q)) *
          (1 - charH p ρ (v i)) := by
    rw [← Finset.sum_sub_distrib]
    have hrew :
        (∑ a ∈ Finset.univ.filter (· ∈ kolountzakisMatolcsiA q),
          (charG q γ₁ γ₂ a - charG q γ₁ γ₂ a * charH p ρ (basisShiftMap p q v a))) =
          ∑ a ∈ Finset.univ.filter (· ∈ kolountzakisMatolcsiA q),
            charG q γ₁ γ₂ a * (1 - charH p ρ (basisShiftMap p q v a)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    rw [hrew]
    let f : Fin 4 → GroupG q := fun i ↦ basePointA q ((i.1 + 1 : ℕ) : ZMod q)
    let S4 : Finset (GroupG q) := Finset.univ.image f
    have hsub : S4 ⊆ Finset.univ.filter (· ∈ kolountzakisMatolcsiA q) := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, basePointA_mem_kolountzakisMatolcsiA q _⟩
    have hzero : ∀ a ∈ Finset.univ.filter (· ∈ kolountzakisMatolcsiA q), a ∉ S4 →
        charG q γ₁ γ₂ a * (1 - charH p ρ (basisShiftMap p q v a)) = 0 := by
      intro a _ ha
      have hnot : ∀ i : Fin 4, a ≠ f i := fun i hEq ↦
        ha (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hEq.symm⟩)
      rw [basisShiftMap_eq_zero_of_not_basePoint v hnot, AddChar.map_zero_eq_one, sub_self,
        mul_zero]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image fun i _ j _ h ↦
      basePointA_succ_injective hq5 h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [basisShiftMap_basePointA_succ hq5 v i]
  linear_combination -hdiff

/-- If $\hat{1}_B(\rho) = 0$, then $\hat{1}_{P_t}(\gamma, \rho) = 0$. -/
theorem fourierTransform_lonelySet_eq_zero_of_B_zero {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    [NeZero q] (v : Fin 4 → GroupH p) (γ₁ : GroupG1) (γ₂ : GroupG2 q) {ρ : GroupH p}
    (hB : fourierTransform (setIndicator (fergusonSothanaphanB p hp2)) (charH p ρ) = 0) :
    fourierTransform (setIndicator (lonelySet p q hp2 v)) (charE p q (γ₁, γ₂) ρ) = 0 := by
  classical
  rw [lonelySet_def, charE_def, fourierTransform_shiftedProduct, hB, zero_mul]

/-- When $\rho = 0$, $\hat{1}_{P_t}(\gamma, 0) = |B| \hat{1}_A(\gamma) = 2p \hat{1}_A(\gamma)$. -/
theorem fourierTransform_lonelySet_rho_zero {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) [NeZero q]
    (v : Fin 4 → GroupH p) (γ₁ : GroupG1) (γ₂ : GroupG2 q) :
    fourierTransform (setIndicator (lonelySet p q hp2 v)) (charE p q (γ₁, γ₂) 0) =
      (2 * p : ℂ) * fourierTransform (setIndicator (kolountzakisMatolcsiA q)) (charG q γ₁ γ₂) := by
  classical
  rw [lonelySet_def, charE_def, fourierTransform_shiftedProduct, charH_zero,
    fourierTransform_setIndicator_zero, ncard_fergusonSothanaphanB p hp2,
    fourierTransform_setIndicator_apply]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp

/-! ### 4. Basis Non-Triviality, Norm Bound, and Non-Vanishing Lemma -/

private theorem zmod_eq_zero_of_stdAddChar_eq_one {p : ℕ} [NeZero p] {x : ZMod p}
    (hx : ZMod.stdAddChar x = 1) : x = 0 := by
  rw [stdAddChar_eq_pow_val] at hx
  have hdvd : p ∣ x.val := (isPrimitiveRoot_stdAddChar_one p).dvd_of_pow_eq_one x.val hx
  have hlt : x.val < p := ZMod.val_lt x
  have hval : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  exact (ZMod.val_eq_zero x).mp hval

/-- For any basis $v$ of $\mathbb{Z}_p^4$ and any nonzero $\rho \in \mathbb{Z}_p^4$, at least one
basis vector satisfies $\rho(v_i) \ne 1$. -/
theorem exists_basis_charH_ne_one {p : ℕ} [Fact p.Prime]
    (v : Module.Basis (Fin 4) (ZMod p) (GroupH p)) {ρ : GroupH p} (hρ : ρ ≠ 0) :
    ∃ i : Fin 4, charH p ρ (v i) ≠ 1 := by
  by_contra hall
  push Not at hall
  have hdot : ∀ i : Fin 4, ρ ⬝ᵥ v i = 0 := fun i ↦ by
    have hi := hall i
    rw [charH_apply] at hi
    exact zmod_eq_zero_of_stdAddChar_eq_one hi
  let L : GroupH p →ₗ[ZMod p] ZMod p :=
    { toFun := fun x ↦ ρ ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add ρ x y
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
  have hL : L = 0 := v.ext fun i ↦ by simpa [L] using hdot i
  apply hρ
  ext j
  have hj := LinearMap.congr_fun hL (Pi.single j (1 : ZMod p))
  simpa [L] using hj

private theorem norm_stdAddChar_eq_one {n : ℕ} [NeZero n] (x : ZMod n) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  rw [stdAddChar_eq_pow_val, norm_pow, stdAddChar_one_eq_exp]
  have hre : (2 * Real.pi * Complex.I / n : ℂ) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hre, Complex.norm_exp_ofReal_mul_I, one_pow]

private theorem norm_one_sub_charH_le_two {p : ℕ} [NeZero p] (ρ x : GroupH p) :
    ‖(1 : ℂ) - charH p ρ x‖ ≤ 2 := by
  calc
    ‖(1 : ℂ) - charH p ρ x‖ ≤ ‖(1 : ℂ)‖ + ‖charH p ρ x‖ := norm_sub_le _ _
    _ = 1 + 1 := by rw [norm_one, charH_apply, norm_stdAddChar_eq_one]
    _ = 2 := by norm_num

/-- Non-vanishing of $\hat{1}_{P_t}(\gamma_1, \gamma_2, \rho)$ whenever $\hat{1}_B(\rho) \ne 0$,
$\rho \ne 0$, and $\gamma_2 \ne 0$ for primes $p > 3$ and $q > 6p^4$. -/
theorem fourierTransform_lonelySet_ne_zero {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : 3 < p) (hq : 6 * p ^ 4 < q) (v : Module.Basis (Fin 4) (ZMod p) (GroupH p))
    {γ₁ : GroupG1} {γ₂ : GroupG2 q} {ρ : GroupH p}
    (hB : fourierTransform (setIndicator (fergusonSothanaphanB p (by omega))) (charH p ρ) ≠ 0)
    (hρ : ρ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    fourierTransform (setIndicator (lonelySet p q (by omega) v)) (charE p q (γ₁, γ₂) ρ) ≠ 0 := by
  classical
  have hp_pos : 0 < p := by omega
  have hq5 : 5 ≤ q := by
    have : 6 * 1 ≤ 6 * p ^ 4 := by nlinarith [pow_pos hp_pos 4]
    omega
  have hq120 : 120 ≤ q := by
    have hp4 : 4 ≤ p := by omega
    have : 6 * 4 ^ 4 ≤ 6 * p ^ 4 := by
      have hpow : 4 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp4 4
      omega
    omega
  have : NeZero (6 * p) := ⟨by omega⟩
  have hcop : (6 * p).Coprime q := by
    rw [Nat.coprime_comm]
    refine (Fact.out : q.Prime).coprime_iff_not_dvd.mpr ?_
    intro hdvd
    have hle : q ≤ 6 * p := Nat.le_of_dvd (by omega) hdvd
    have h6p : 6 * p ≤ 6 * p ^ 4 := by
      have : p ≤ p ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) p
      omega
    omega
  rw [fourierTransform_lonelySet_eq (by omega) hq5 v γ₁ γ₂ ρ]
  refine mul_ne_zero hB ?_
  let innerSum : ZMod q → ℂ :=
    fun u₂ ↦ ∑ u₁ : GroupG1 with u₁ ∈ layerSubgroupA u₂.val, charG1 γ₁ u₁
  let shiftCoeff : ZMod q → ℂ := fun u₂ ↦
    if h : 1 ≤ u₂.val ∧ u₂.val ≤ 4 then 1 - charH p ρ (v ⟨u₂.val - 1, by omega⟩) else 0
  let β : ZMod q → ℂ := fun u₂ ↦ innerSum u₂ - shiftCoeff u₂
  have hshift_zero : shiftCoeff 0 = 0 := by
    simp [shiftCoeff]
  have hshift_succ (i : Fin 4) :
      shiftCoeff ((i.1 + 1 : ℕ) : ZMod q) = 1 - charH p ρ (v i) := by
    have hval : ((i.1 + 1 : ℕ) : ZMod q).val = i.1 + 1 := ZMod.val_natCast_of_lt (by omega)
    dsimp only [shiftCoeff]
    split_ifs with hbd
    · have hfin : (⟨((i.1 + 1 : ℕ) : ZMod q).val - 1, by omega⟩ : Fin 4) = i := by
        ext
        dsimp only
        omega
      rw [hfin]
    · exfalso; exact hbd ⟨by omega, by omega⟩
  have hshift_norm (u₂ : ZMod q) : ‖shiftCoeff u₂‖ ≤ 2 := by
    dsimp only [shiftCoeff]
    split_ifs
    · exact norm_one_sub_charH_le_two ρ _
    · simp
  have hshift_sum :
      (∑ i : Fin 4, charG q γ₁ γ₂ (basePointA q ((i.1 + 1 : ℕ) : ZMod q)) *
        (1 - charH p ρ (v i))) =
        ∑ u₂ : ZMod q, shiftCoeff u₂ * ZMod.stdAddChar (γ₂ * u₂) := by
    let g : Fin 4 → ZMod q := fun i ↦ ((i.1 + 1 : ℕ) : ZMod q)
    have hg_inj : Function.Injective g := by
      intro i j hij
      have hval := congrArg ZMod.val hij
      dsimp only [g] at hval
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      ext
      omega
    let S4 : Finset (ZMod q) := Finset.univ.image g
    have hzero : ∀ u₂ ∈ (Finset.univ : Finset (ZMod q)), u₂ ∉ S4 →
        shiftCoeff u₂ * ZMod.stdAddChar (γ₂ * u₂) = 0 := by
      intro u₂ _ hu₂
      dsimp only [shiftCoeff]
      split_ifs with hbd
      · exfalso
        let i : Fin 4 := ⟨u₂.val - 1, by omega⟩
        apply hu₂
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        dsimp only [g, i]
        have hadd : u₂.val - 1 + 1 = u₂.val := by omega
        rw [hadd, ZMod.natCast_zmod_val]
      · simp
    rw [← Finset.sum_subset (Finset.subset_univ S4) hzero,
      Finset.sum_image fun i _ j _ h ↦ hg_inj h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [g]
    rw [hshift_succ i, basePointA_def, charG_apply, AddChar.map_zero_eq_one, one_mul,
      charG2_apply, mul_comm]
    dsimp only
    rw [mul_comm ((i.1 + 1 : ℕ) : ZMod q) γ₂]
  have hexpr :
      fourierTransform (setIndicator (kolountzakisMatolcsiA q)) (charG q γ₁ γ₂) -
        (∑ i : Fin 4, charG q γ₁ γ₂ (basePointA q ((i.1 + 1 : ℕ) : ZMod q)) *
          (1 - charH p ρ (v i))) =
        ∑ u₂ : ZMod q, β u₂ * ZMod.stdAddChar (γ₂ * u₂) := by
    rw [fourierTransform_kolountzakisMatolcsiA q γ₁ γ₂, hshift_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    simp only [β, innerSum, charG2_apply]
    rw [mul_comm u₂ γ₂]
    ring
  rw [hexpr]
  have hβ_mem : ∀ u₂ : ZMod q, β u₂ ∈ cyclotomicSubfield (6 * p) := by
    intro u₂
    refine sub_mem ?_ ?_
    · refine sum_mem fun u₁ _ ↦ ?_
      rw [charG1_apply]
      exact stdAddChar_zmodSix_mem_cyclotomicSubfield_six_mul p _
    · dsimp only [shiftCoeff]
      split_ifs
      · refine sub_mem (one_mem _) ?_
        rw [charH_apply]
        exact stdAddChar_zmod_mem_cyclotomicSubfield_six_mul p _
      · exact zero_mem _
  intro hsum
  have hall_eq := eq_of_sum_stdAddChar_mul_eq_zero_of_mem_cyclotomicSubfield hcop hγ₂ hβ_mem hsum
  by_cases hγ₁_zero : γ₁ = 0
  · subst hγ₁_zero
    obtain ⟨i, hi⟩ := exists_basis_charH_ne_one v hρ
    have hEq := hall_eq ((i.1 + 1 : ℕ) : ZMod q) 0
    simp only [β, innerSum, sum_charG1_layerSubgroupA_zero, hshift_succ i, hshift_zero,
      sub_zero] at hEq
    exact hi (by linear_combination hEq)
  · by_cases hγ₁_E : γ₁ ∈ nonRootSetE
    · obtain ⟨⟨u₂₁, hu₂₁⟩, ⟨u₂₂, hu₂₂⟩⟩ :=
        exists_layer_innerSum_zero_and_pos_of_mem_nonRootSetE hq120 hγ₁_E
      have hEq := hall_eq u₂₁ u₂₂
      have h64 : (6 ^ 4 : ℂ) = shiftCoeff u₂₂ - shiftCoeff u₂₁ := by
        have h1 : β u₂₁ = -shiftCoeff u₂₁ := by
          dsimp only [β, innerSum]
          rw [hu₂₁, zero_sub]
        have h2 : β u₂₂ = (6 ^ 4 : ℂ) - shiftCoeff u₂₂ := by
          dsimp only [β, innerSum]
          rw [hu₂₂]
        linear_combination -h2 + h1 - hEq
      have hnorm : ‖(6 ^ 4 : ℂ)‖ ≤ 4 := by
        rw [h64]
        calc
          ‖shiftCoeff u₂₂ - shiftCoeff u₂₁‖ ≤ ‖shiftCoeff u₂₂‖ + ‖shiftCoeff u₂₁‖ :=
            norm_sub_le _ _
          _ ≤ 2 + 2 := add_le_add (hshift_norm u₂₂) (hshift_norm u₂₁)
          _ = 4 := by norm_num
      have hval : ‖(6 ^ 4 : ℂ)‖ = (6 ^ 4 : ℝ) := by norm_num
      rw [hval] at hnorm
      norm_num at hnorm
    · obtain ⟨i, hi⟩ := exists_basis_charH_ne_one v hρ
      have hEq := hall_eq ((i.1 + 1 : ℕ) : ZMod q) 0
      have h0_1 : innerSum ((i.1 + 1 : ℕ) : ZMod q) = 0 :=
        sum_charG1_layerSubgroupA_eq_zero_of_not_mem hγ₁_zero hγ₁_E _
      have h0_2 : innerSum 0 = 0 :=
        sum_charG1_layerSubgroupA_eq_zero_of_not_mem hγ₁_zero hγ₁_E _
      simp only [β, h0_1, h0_2, hshift_succ i, hshift_zero, sub_zero, zero_sub] at hEq
      exact hi (by linear_combination hEq)

end Papers.arxiv_2410_04948
