module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomoki Nakanishi,
"Addendum to 'Structure of seeds in generalized cluster algebras'",
arXiv:2406.07582 (v1), https://arxiv.org/abs/2406.07582v1.
Original paper copyright (c) 2024 Tomoki Nakanishi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2406_07582.ExtendedSeedMutation

/-!
# Tropical Specialization, Generalized $c$-Vectors, $g$-Vectors, and Duality

Formalizes the tropical $Y$-seed specialization and $c$- and $g$-vector duality of
`[Nak15, Section 3]` under the addendum's extended exchange data $z_{k, s} \in
\mathbb{Z}_{\ge 0}\mathbb{P}$ and $\tilde z_{k, s} \in \mathbb{P} \sqcup \{0\}$
(`arXiv:2406.07582v1`, `24n2.tex`, lines 87–89):

1. **Tropical specialization (`trivialTropicalHom`, `AddendumExchangeData.toTropical`)**:
   Maps any `D : AddendumExchangeData K ℙ` into `TropicalIntVec K := K → TropicalInt` and proves
   that because $z_{k, 0} = z_{k, d_k} = 1$, the tropical denominator
   $\bigoplus_{s=0}^{d_k} \tilde z_{k, s}^{\mathrm{trop}} y_k^{\varepsilon s}$ has $j$-th
   valuation $-(d_k : \mathbb{Z}) (-\varepsilon c_{kj})^+$, independent of intermediate vanishing
   or non-vanishing $\tilde z_{k, s}$.
2. **Generalized $c$-matrices and $g$-matrices (`addendumCMatrixAtWord`, `addendumGMatrixAtWord`)**:
   Defines mutation of $c$-vectors and $g$-vectors along arbitrary words `w : List K`, proves
   sign independence in $\varepsilon \in \{1, -1\}$, sign-coherent $c$-vector specialization, and
   exact agreement with `AddendumYSeed.mutateWord` over `TropicalIntVec K`.
3. **Fundamental $c$- and $g$-vector duality (`addendumGMatrix_mul_generalizedMatrixAtWord`,
   `[Nak15, Prop. 3.14]`)**:
   Proves $G_w B_w = B^0 C_w^T$ unconditionally for every skew-symmetrizable initial matrix $B^0$,
   every degree vector $\mathbf{d}$, and every mutation word $w$.

## Main declarations

- `Papers.arxiv_2406_07582.trivialTropicalHom`,
  `Papers.arxiv_2406_07582.AddendumExchangeData.toTropical`,
  `Papers.arxiv_2406_07582.tropicalCMatrix_addendumYDenom_apply`
- `Papers.arxiv_2406_07582.generalizedMatrixAtWord`,
  `Papers.arxiv_2406_07582.addendumCMatrixMutationAux`,
  `Papers.arxiv_2406_07582.addendumCMatrixMutation`,
  `Papers.arxiv_2406_07582.addendumCMatrixAtWord`,
  `Papers.arxiv_2406_07582.tropicalCMatrix_mutateWord_toTropical_eq`
- `Papers.arxiv_2406_07582.addendumGMatrixMutationAux`,
  `Papers.arxiv_2406_07582.addendumGMatrixMutation`,
  `Papers.arxiv_2406_07582.addendumGMatrixAtWord`,
  `Papers.arxiv_2406_07582.addendumGMatrix_mul_generalizedMatrixAtWord`

## Source correspondence

- `24n2.tex`, lines 87–89 (`[Nak15, Section 3, Prop. 3.10, Prop. 3.14]`):
  `AddendumExchangeData.toTropical`, `tropicalCMatrix_addendumYDenom_apply`,
  `addendumCMatrixAtWord`, `tropicalCMatrix_mutateWord_toTropical_eq`, `addendumGMatrixAtWord`,
  `addendumGMatrix_mul_generalizedMatrixAtWord`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_07582

open TauCeti

/-! ### 1. Tropical Specialization of Extended Exchange Data -/

section TropicalSpecialization
/-- Trivial `CoefficientSemifieldHom ℙ (TropicalIntVec K)` sending every element to `1`. -/
def trivialTropicalHom (ℙ K : Type*) [CoefficientSemifield ℙ] :
    CoefficientSemifieldHom ℙ (TropicalIntVec K) where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (mul_one 1).symm
  map_add' _ _ := by
    funext j; apply TropicalInt.ext
    change (1 : TropicalInt).val = ((1 : TropicalInt) + (1 : TropicalInt)).val
    rw [TropicalInt.val_add, TropicalInt.val_one, min_self]

/-- Evaluation of `trivialTropicalHom ℙ K` is identically `1`. -/
@[simp, grind =] theorem trivialTropicalHom_apply (ℙ K : Type*) [CoefficientSemifield ℙ] (p : ℙ) :
    trivialTropicalHom ℙ K p = 1 := rfl

/-- Canonical tropical specialization of `D : AddendumExchangeData K ℙ` into
`TropicalIntVec K`. -/
noncomputable def AddendumExchangeData.toTropical {K ℙ : Type*} [CoefficientSemifield ℙ]
    (D : AddendumExchangeData K ℙ) : AddendumExchangeData K (TropicalIntVec K) :=
  D.map (trivialTropicalHom ℙ K)

/-- Degree tuple of `D.toTropical` equals `D.d`. -/
@[simp, grind =] theorem AddendumExchangeData.toTropical_d {K ℙ : Type*} [CoefficientSemifield ℙ]
    (D : AddendumExchangeData K ℙ) : D.toTropical.d = D.d := rfl

/-- For `D.toTropical`, every nonzero `D.tildeZ k s` specializes to `.of 1`, and `0` to `0`. -/
theorem AddendumExchangeData.toTropical_tildeZ_eq {K ℙ : Type*} [CoefficientSemifield ℙ]
    (D : AddendumExchangeData K ℙ) (k : K) (s : Fin (D.d k + 1))
    [Decidable (D.z k s = 0)] :
    D.toTropical.tildeZ k s = if D.z k s = 0 then 0 else SemifieldAdjoinZero.of 1 := by
  change (D.map (trivialTropicalHom ℙ K)).tildeZ k s = _
  rw [AddendumExchangeData.tildeZ_map, AddendumExchangeData.tildeZ_def]
  split_ifs with hz
  · rw [hz, map_zero, map_zero]
  · have hne : semifieldTilde (D.z k s) ≠ 0 := by rwa [ne_eq, semifieldTilde_eq_zero_iff]
    obtain ⟨p, hp⟩ := SemifieldAdjoinZero.ne_zero_iff_exists.mp hne
    rw [hp, SemifieldAdjoinZero.mapHom_of, trivialTropicalHom_apply]

private lemma tropical_sum_denom_bound {d : ℕ} (z : Fin (d + 1) → SemifieldAdjoinZero TropicalInt)
    (hz0 : z 0 = SemifieldAdjoinZero.of 1)
    (hzd : z ⟨d, Nat.lt_succ_self d⟩ = SemifieldAdjoinZero.of 1)
    (hz_elem : ∀ s : Fin (d + 1), z s = 0 ∨ z s = SemifieldAdjoinZero.of 1) (c : ℤ) :
    (∑ s : Fin (d + 1), z s * SemifieldAdjoinZero.of (TropicalInt.ofAdd (c * (s.1 : ℤ)))) =
      SemifieldAdjoinZero.of (TropicalInt.ofAdd (-((d : ℤ) * (-c)⁺))) := by
  have hexists : (∑ s : Fin (d + 1),
      z s * SemifieldAdjoinZero.of (TropicalInt.ofAdd (c * (s.1 : ℤ)))) ≠ 0 :=
    SemifieldAdjoinZero.sum_ne_zero_of_exists_ne_zero ⟨0, Finset.mem_univ 0, by simp [hz0]⟩
  obtain ⟨w, hw⟩ := SemifieldAdjoinZero.ne_zero_iff_exists.mp hexists
  rw [hw]; congr 1; apply TropicalInt.ext
  have hle_all : ∀ s : Fin (d + 1), w.val ≤ c * (s.1 : ℤ) ∨ z s = 0 := fun s ↦ by
    rcases hz_elem s with h0 | h1
    · exact Or.inr h0
    · left
      have hterm : z s * SemifieldAdjoinZero.of (TropicalInt.ofAdd (c * (s.1 : ℤ))) =
          SemifieldAdjoinZero.of (TropicalInt.ofAdd (c * (s.1 : ℤ))) := by
        rw [h1, SemifieldAdjoinZero.of_one, one_mul]
      have hsplit : SemifieldAdjoinZero.of w =
          SemifieldAdjoinZero.of (TropicalInt.ofAdd (c * (s.1 : ℤ))) +
            ∑ t ∈ Finset.univ.erase s,
              z t * SemifieldAdjoinZero.of (TropicalInt.ofAdd (c * (t.1 : ℤ))) := by
        rw [← hw, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), hterm]
      cases hrem : ∑ t ∈ Finset.univ.erase s,
          z t * SemifieldAdjoinZero.of (TropicalInt.ofAdd (c * (t.1 : ℤ))) with
      | zero =>
        rw [hrem, SemifieldAdjoinZero.zero_def, add_zero, SemifieldAdjoinZero.of_inj] at hsplit
        rw [hsplit, TropicalInt.val_ofAdd]
      | of u =>
        rw [hrem, SemifieldAdjoinZero.of_add, SemifieldAdjoinZero.of_inj] at hsplit
        rw [hsplit, TropicalInt.val_add, TropicalInt.val_ofAdd]
        exact min_le_left _ _
  have hw0 : w.val ≤ 0 := by
    have h0 := hle_all 0
    simp only [hz0, Fin.val_zero, Nat.cast_zero, mul_zero, SemifieldAdjoinZero.of_ne_zero,
      or_false] at h0
    exact h0
  have hwd : w.val ≤ (d : ℤ) * c := by
    have hd := hle_all ⟨d, Nat.lt_succ_self d⟩
    simp only [hzd, SemifieldAdjoinZero.of_ne_zero, or_false] at hd; linarith
  have hge : -((d : ℤ) * (-c)⁺) ≤ w.val := by
    have hsum_ge : ∀ (S : Finset (Fin (d + 1))) (u : TropicalInt),
        (∑ s ∈ S, z s * SemifieldAdjoinZero.of (TropicalInt.ofAdd (c * (s.1 : ℤ)))) =
          SemifieldAdjoinZero.of u → -((d : ℤ) * (-c)⁺) ≤ u.val := by
      classical
      intro S
      induction S using Finset.induction_on with
      | empty => intro u hu; simp at hu
      | insert a S ha ih =>
        intro u hu
        rw [Finset.sum_insert ha] at hu
        have ha_bound : -((d : ℤ) * (-c)⁺) ≤ c * (a.1 : ℤ) := by
          have ha_le : (a.1 : ℤ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ a.2
          have ha_nonneg : (0 : ℤ) ≤ (a.1 : ℤ) := Nat.cast_nonneg _
          rcases le_total 0 c with hc | hc
          · have hnp : (-c)⁺ = 0 := posPart_eq_zero.mpr (by omega)
            rw [hnp, mul_zero, neg_zero]; exact mul_nonneg hc ha_nonneg
          · have hnp : (-c)⁺ = -c := posPart_eq_self.mpr (by omega)
            rw [hnp]; nlinarith
        rcases hz_elem a with hza | hza
        · rw [hza, zero_mul, zero_add] at hu; exact ih u hu
        · rw [hza, SemifieldAdjoinZero.of_one, one_mul] at hu
          cases hS : ∑ s ∈ S,
              z s * SemifieldAdjoinZero.of (TropicalInt.ofAdd (c * (s.1 : ℤ))) with
          | zero =>
            rw [hS, SemifieldAdjoinZero.zero_def, add_zero, SemifieldAdjoinZero.of_inj] at hu
            rw [← hu, TropicalInt.val_ofAdd]; exact ha_bound
          | of v =>
            rw [hS, SemifieldAdjoinZero.of_add, SemifieldAdjoinZero.of_inj] at hu
            rw [← hu, TropicalInt.val_add, TropicalInt.val_ofAdd]
            exact le_min ha_bound (ih v hS)
    exact hsum_ge Finset.univ w hw
  have hmin_le : w.val ≤ -((d : ℤ) * (-c)⁺) := by
    rcases le_total 0 c with hc | hc
    · have hnp : (-c)⁺ = 0 := posPart_eq_zero.mpr (by omega)
      rw [hnp, mul_zero, neg_zero]; exact hw0
    · have hnp : (-c)⁺ = -c := posPart_eq_self.mpr (by omega)
      rw [hnp]; linarith
  rw [TropicalInt.val_ofAdd]; omega

/-- Exact tropical valuation of `addendumYDenom D.toTropical y k ε` (`24n2.tex`, lines 87–89):
intermediate vanishing/non-vanishing $\tilde z_{k, s}$ do not affect the tropical minimum. -/
theorem tropicalCMatrix_addendumYDenom_apply {K ℙ : Type*} [CoefficientSemifield ℙ]
    (D : AddendumExchangeData K ℙ) (y : K → TropicalIntVec K) (k j : K) (ε : ℤ) :
    (addendumYDenom D.toTropical y k ε j).val = -((D.d k : ℤ) * (-ε * (y k j).val)⁺) := by
  classical
  let evalJ : CoefficientSemifieldHom (TropicalIntVec K) TropicalInt :=
    { toFun := fun f ↦ f j, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have heval : SemifieldAdjoinZero.of (addendumYDenom D.toTropical y k ε j) =
      ∑ s : Fin (D.d k + 1),
        (if D.z k s = 0 then (0 : SemifieldAdjoinZero TropicalInt)
         else SemifieldAdjoinZero.of 1) *
          SemifieldAdjoinZero.of (TropicalInt.ofAdd ((ε * (y k j).val) * (s.1 : ℤ))) := by
    have hmap := congr_arg (SemifieldAdjoinZero.mapHom evalJ) (of_addendumYDenom D.toTropical y k ε)
    rw [SemifieldAdjoinZero.mapHom_of, map_sum] at hmap
    change SemifieldAdjoinZero.of (addendumYDenom D.toTropical y k ε j) = _ at hmap
    rw [hmap]; simp only [AddendumExchangeData.toTropical_d]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, SemifieldAdjoinZero.mapHom_of, D.toTropical_tildeZ_eq]
    have harg : evalJ (y k ^ (ε * (s.1 : ℤ))) =
        TropicalInt.ofAdd (ε * (y k j).val * (s.1 : ℤ)) := by
      apply TropicalInt.ext
      change (y k j ^ (ε * (s.1 : ℤ))).val = _
      rw [TropicalInt.val_zpow, TropicalInt.val_ofAdd]; ring
    rw [harg]; split_ifs <;> rfl
  have hsum := tropical_sum_denom_bound
    (fun s : Fin (D.d k + 1) ↦ if D.z k s = 0 then (0 : SemifieldAdjoinZero TropicalInt)
      else SemifieldAdjoinZero.of 1)
    (by simp) (by simp)
    (fun s ↦ by split_ifs <;> simp) (ε * (y k j).val)
  rw [← heval, SemifieldAdjoinZero.of_inj] at hsum
  rw [hsum, TropicalInt.val_ofAdd, neg_mul]
end TropicalSpecialization

/-! ### 2. Generalized Matrix, $c$-Matrix, and $g$-Matrix Mutation Along Words -/

section GeneralizedMatrices
variable {K : Type*} [DecidableEq K]

/-- Iterated generalized exchange matrix mutation along `w : List K`. -/
def generalizedMatrixAtWord (d : K → ℕ) (B₀ : Matrix K K ℤ) (w : List K) : Matrix K K ℤ :=
  w.foldl (generalizedMatrixMutation d) B₀
/-- Definitional unfolding of `generalizedMatrixAtWord`. -/
theorem generalizedMatrixAtWord_def (d : K → ℕ) (B₀ : Matrix K K ℤ) (w : List K) :
    generalizedMatrixAtWord d B₀ w = w.foldl (generalizedMatrixMutation d) B₀ := rfl
/-- Empty-word matrix equals `B₀`. -/
@[simp, grind =] theorem generalizedMatrixAtWord_nil (d : K → ℕ) (B₀ : Matrix K K ℤ) :
    generalizedMatrixAtWord d B₀ [] = B₀ := rfl
/-- Appending a single step `k` mutates `generalizedMatrixAtWord d B₀ w` in direction `k`. -/
@[simp, grind =] theorem generalizedMatrixAtWord_append_singleton (d : K → ℕ) (B₀ : Matrix K K ℤ)
    (w : List K) (k : K) :
    generalizedMatrixAtWord d B₀ (w ++ [k]) =
      generalizedMatrixMutation d (generalizedMatrixAtWord d B₀ w) k := by
  simp [generalizedMatrixAtWord_def, List.foldl_append]

/-- Any skew-symmetrizable matrix has zero diagonal along every mutation word. -/
theorem generalizedMatrixAtWord_diag_eq_zero (d : K → ℕ) {B₀ : Matrix K K ℤ} {s : K → ℤ}
    (hskew : B₀.IsSkewSymmetrizer s) (w : List K) (i : K) :
    generalizedMatrixAtWord d B₀ w i i = 0 := by
  have hw : (generalizedMatrixAtWord d B₀ w).IsSkewSymmetrizer s := by
    induction w using List.reverseRecOn with
    | nil => exact hskew
    | append_singleton u k ih =>
      rw [generalizedMatrixAtWord_append_singleton]; exact ih.generalizedMatrixMutation d k
  have hdiag := hw.mul_apply i i
  have hpos := hw.pos i
  nlinarith

/-- Sign-indexed generalized $c$-matrix mutation in direction `k : K` (`[Nak15, Prop. 3.10]`). -/
def addendumCMatrixMutationAux (d : K → ℕ) (ε : ℤ) (C B : Matrix K K ℤ) (k : K) : Matrix K K ℤ :=
  Matrix.of fun i j ↦ if i = k then -C k j
    else C i j + (d k : ℤ) * ((ε * B k i)⁺ * C k j + B k i * (-ε * C k j)⁺)
/-- Entrywise formula for `addendumCMatrixMutationAux`. -/
@[simp, grind =] theorem addendumCMatrixMutationAux_apply (d : K → ℕ) (ε : ℤ) (C B : Matrix K K ℤ)
    (k i j : K) : addendumCMatrixMutationAux d ε C B k i j = if i = k then -C k j
      else C i j + (d k : ℤ) * ((ε * B k i)⁺ * C k j + B k i * (-ε * C k j)⁺) := rfl

/-- Sign independence of `addendumCMatrixMutationAux`: `ε = -1` equals `ε = 1`. -/
@[simp, grind =] theorem addendumCMatrixMutationAux_neg_one (d : K → ℕ) (C B : Matrix K K ℤ)
    (k : K) : addendumCMatrixMutationAux d (-1) C B k = addendumCMatrixMutationAux d 1 C B k := by
  ext i j; simp only [addendumCMatrixMutationAux_apply]
  obtain rfl | hik := eq_or_ne i k; · simp
  simp only [hik, ↓reduceIte, neg_one_mul, neg_neg, one_mul, posPart_neg]
  have hB : (B k i)⁻ + B k i = (B k i)⁺ := by have := posPart_sub_negPart (B k i); omega
  have hC : (C k j)⁻ + C k j = (C k j)⁺ := by have := posPart_sub_negPart (C k j); omega
  congr 1; congr 1
  calc (B k i)⁻ * C k j + B k i * (C k j)⁺
      = (B k i)⁻ * C k j + B k i * ((C k j)⁻ + C k j) := by rw [hC]
    _ = ((B k i)⁻ + B k i) * C k j + B k i * (C k j)⁻ := by ring
    _ = (B k i)⁺ * C k j + B k i * (C k j)⁻ := by rw [hB]

/-- Canonical sign-independent generalized $c$-matrix mutation in direction `k : K`. -/
def addendumCMatrixMutation (d : K → ℕ) (C B : Matrix K K ℤ) (k : K) : Matrix K K ℤ :=
  addendumCMatrixMutationAux d 1 C B k
/-- Entrywise formula for `addendumCMatrixMutation`. -/
@[simp, grind =] theorem addendumCMatrixMutation_apply (d : K → ℕ) (C B : Matrix K K ℤ)
    (k i j : K) : addendumCMatrixMutation d C B k i j = if i = k then -C k j
      else C i j + (d k : ℤ) * ((B k i)⁺ * C k j + B k i * (-C k j)⁺) := by
  simp [addendumCMatrixMutation, addendumCMatrixMutationAux_apply]
/-- Sign independence for any `ε ∈ {1, -1}` on `addendumCMatrixMutationAux`. -/
theorem addendumCMatrixMutationAux_eq_of_sign (d : K → ℕ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (C B : Matrix K K ℤ) (k : K) :
    addendumCMatrixMutationAux d ε C B k = addendumCMatrixMutation d C B k := by
  rcases hε with rfl | rfl; · rfl
  exact addendumCMatrixMutationAux_neg_one d C B k

/-- When the `k`-th $c$-vector row is nonzero and sign-coherent, `addendumCMatrixMutation`
simplifies to the sign-coherent update `C i j + (cVectorSign (C k) * d k * B k i)⁺ * C k j`. -/
theorem addendumCMatrixMutation_of_isSignCoherentVec [Fintype K] (d : K → ℕ) (C B : Matrix K K ℤ)
    {k : K} (hc0 : C k ≠ 0) (hc : IsSignCoherentVec (C k)) :
    addendumCMatrixMutation d C B k = Matrix.of fun i j ↦ if i = k then -C k j
      else C i j + (cVectorSign (C k) * (d k : ℤ) * B k i)⁺ * C k j := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc0
  ext i j; simp only [addendumCMatrixMutation_apply, Matrix.of_apply]
  obtain rfl | hik := eq_or_ne i k; · simp
  simp only [hik, ↓reduceIte]
  rcases hc with hpos | hneg
  · have hsign : cVectorSign (C k) = 1 :=
      cVectorSign_eq_one_iff.mpr ⟨j₀, lt_of_le_of_ne (hpos j₀) (Ne.symm hj₀)⟩
    have hnp : (-C k j)⁺ = 0 := posPart_eq_zero.mpr (by have := hpos j; omega)
    have hdk : (1 * (d k : ℤ) * B k i)⁺ = (d k : ℤ) * (B k i)⁺ := by
      rcases le_total 0 (B k i) with hb | hb
      · rw [posPart_eq_self.mpr (by positivity), posPart_eq_self.mpr hb]; ring
      · rw [posPart_eq_zero.mpr (by nlinarith), posPart_eq_zero.mpr hb, mul_zero]
    rw [hsign, hnp, mul_zero, add_zero, hdk]; ring
  · have hsign : cVectorSign (C k) = -1 := cVectorSign_eq_neg_one_iff.mpr hneg
    have hnp : (-C k j)⁺ = -C k j := posPart_eq_self.mpr (by have := hneg j; omega)
    have hsub : (B k i)⁺ - B k i = (-B k i)⁺ := by
      rw [posPart_neg]; have := posPart_sub_negPart (B k i); omega
    have hdk : (-1 * (d k : ℤ) * B k i)⁺ = (d k : ℤ) * (-B k i)⁺ := by
      rcases le_total 0 (B k i) with hb | hb
      · rw [posPart_eq_zero.mpr (by nlinarith), posPart_eq_zero.mpr (by omega), mul_zero]
      · rw [posPart_eq_self.mpr (by nlinarith), posPart_eq_self.mpr (by omega)]; ring
    rw [hsign, hnp, hdk, ← hsub]; ring

/-- Sign-indexed generalized $g$-matrix mutation in direction `k : K` (`[Nak15, eq. (3.15)]`). -/
def addendumGMatrixMutationAux [Fintype K] (d : K → ℕ) (ε : ℤ)
    (G C B B₀ : Matrix K K ℤ) (k : K) : Matrix K K ℤ :=
  Matrix.of fun m j ↦ if j = k then
    -G m k + (d k : ℤ) * ∑ r : K, (-ε * B r k)⁺ * G m r -
      (d k : ℤ) * ∑ l : K, B₀ m l * (-ε * C k l)⁺
  else G m j
/-- Entrywise formula for `addendumGMatrixMutationAux`. -/
@[simp, grind =] theorem addendumGMatrixMutationAux_apply [Fintype K] (d : K → ℕ) (ε : ℤ)
    (G C B B₀ : Matrix K K ℤ) (k m j : K) :
    addendumGMatrixMutationAux d ε G C B B₀ k m j = if j = k then
      -G m k + (d k : ℤ) * ∑ r : K, (-ε * B r k)⁺ * G m r -
        (d k : ℤ) * ∑ l : K, B₀ m l * (-ε * C k l)⁺
    else G m j := rfl

/-- Canonical generalized $g$-matrix mutation in direction `k : K`. -/
def addendumGMatrixMutation [Fintype K] (d : K → ℕ)
    (G C B B₀ : Matrix K K ℤ) (k : K) : Matrix K K ℤ :=
  addendumGMatrixMutationAux d 1 G C B B₀ k
/-- Entrywise formula for `addendumGMatrixMutation`. -/
@[simp, grind =] theorem addendumGMatrixMutation_apply [Fintype K] (d : K → ℕ)
    (G C B B₀ : Matrix K K ℤ) (k m j : K) :
    addendumGMatrixMutation d G C B B₀ k m j = if j = k then
      -G m k + (d k : ℤ) * ∑ r : K, (-B r k)⁺ * G m r -
        (d k : ℤ) * ∑ l : K, B₀ m l * (-C k l)⁺
    else G m j := by
  simp [addendumGMatrixMutation, addendumGMatrixMutationAux_apply]

/-- Single-step state update tracking `(B_w, C_w, G_w)`. -/
def addendumTripleStep [Fintype K] (d : K → ℕ) (B₀ : Matrix K K ℤ)
    (st : Matrix K K ℤ × Matrix K K ℤ × Matrix K K ℤ) (k : K) :
    Matrix K K ℤ × Matrix K K ℤ × Matrix K K ℤ :=
  (generalizedMatrixMutation d st.1 k,
   addendumCMatrixMutation d st.2.1 st.1 k,
   addendumGMatrixMutation d st.2.2 st.2.1 st.1 B₀ k)

/-- Generalized $c$-matrix along mutation word `w : List K`. -/
def addendumCMatrixAtWord [Fintype K] (d : K → ℕ) (B₀ : Matrix K K ℤ) (w : List K) :
    Matrix K K ℤ :=
  (w.foldl (addendumTripleStep d B₀) (B₀, 1, 1)).2.1

/-- Generalized $g$-matrix along mutation word `w : List K`. -/
def addendumGMatrixAtWord [Fintype K] (d : K → ℕ) (B₀ : Matrix K K ℤ) (w : List K) :
    Matrix K K ℤ :=
  (w.foldl (addendumTripleStep d B₀) (B₀, 1, 1)).2.2

private lemma addendumTripleStep_fst [Fintype K] (d : K → ℕ) (B₀ : Matrix K K ℤ) (w : List K) :
    (w.foldl (addendumTripleStep d B₀) (B₀, 1, 1)).1 = generalizedMatrixAtWord d B₀ w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u k ih =>
    rw [List.foldl_append, generalizedMatrixAtWord_append_singleton, ← ih]; rfl

/-- Empty-word $c$-matrix equals `1`. -/
@[simp, grind =] theorem addendumCMatrixAtWord_nil [Fintype K] (d : K → ℕ) (B₀ : Matrix K K ℤ) :
    addendumCMatrixAtWord d B₀ [] = 1 := rfl
/-- Appending a single step `k` mutates `addendumCMatrixAtWord d B₀ w` in direction `k`. -/
@[simp, grind =] theorem addendumCMatrixAtWord_append_singleton [Fintype K] (d : K → ℕ)
    (B₀ : Matrix K K ℤ) (w : List K) (k : K) :
    addendumCMatrixAtWord d B₀ (w ++ [k]) =
      addendumCMatrixMutation d (addendumCMatrixAtWord d B₀ w)
        (generalizedMatrixAtWord d B₀ w) k := by
  simp only [addendumCMatrixAtWord, List.foldl_append, List.foldl_cons, List.foldl_nil,
    addendumTripleStep, addendumTripleStep_fst]

/-- Empty-word $g$-matrix equals `1`. -/
@[simp, grind =] theorem addendumGMatrixAtWord_nil [Fintype K] (d : K → ℕ) (B₀ : Matrix K K ℤ) :
    addendumGMatrixAtWord d B₀ [] = 1 := rfl
/-- Appending a single step `k` mutates `addendumGMatrixAtWord d B₀ w` in direction `k`. -/
@[simp, grind =] theorem addendumGMatrixAtWord_append_singleton [Fintype K] (d : K → ℕ)
    (B₀ : Matrix K K ℤ) (w : List K) (k : K) :
    addendumGMatrixAtWord d B₀ (w ++ [k]) =
      addendumGMatrixMutation d (addendumGMatrixAtWord d B₀ w)
        (addendumCMatrixAtWord d B₀ w) (generalizedMatrixAtWord d B₀ w) B₀ k := by
  simp only [addendumGMatrixAtWord, addendumCMatrixAtWord, List.foldl_append, List.foldl_cons,
    List.foldl_nil, addendumTripleStep, addendumTripleStep_fst]

/-- Exact agreement between `tropicalCMatrix` of
`(tropicalInitialYSeed B₀).mutateWord D.toTropical w` and `addendumCMatrixAtWord D.d B₀ w`
(`24n2.tex`, lines 87–89). -/
theorem tropicalCMatrix_mutateWord_toTropical_eq {ℙ : Type*} [Fintype K]
    [CoefficientSemifield ℙ] (D : AddendumExchangeData K ℙ) (B₀ : Matrix K K ℤ) (w : List K) :
    tropicalCMatrix
        ((⟨(tropicalInitialYSeed B₀).y, B₀⟩ : AddendumYSeed K (TropicalIntVec K)).mutateWord
          D.toTropical w).y =
      addendumCMatrixAtWord D.d B₀ w := by
  induction w using List.reverseRecOn with
  | nil =>
    ext i j; simp [tropicalInitialYSeed_def]
  | append_singleton u k ih =>
    have hB : ((⟨(tropicalInitialYSeed B₀).y, B₀⟩ : AddendumYSeed K (TropicalIntVec K)).mutateWord
        D.toTropical u).B = generalizedMatrixAtWord D.d B₀ u := by
      rw [AddendumYSeed.mutateWord_B]; rfl
    rw [AddendumYSeed.mutateWord_append_singleton, AddendumYSeed.mutate_y,
      addendumCMatrixAtWord_append_singleton, ← ih, ← hB]
    ext i j
    rw [tropicalCMatrix_apply, addendumCMatrixMutation_apply]
    obtain rfl | hik := eq_or_ne i k
    · simp
    · simp only [hik, ↓reduceIte, addendumYTupleMutation_apply_of_ne _ _ _ hik]
      set s_u := (⟨(tropicalInitialYSeed B₀).y, B₀⟩ : AddendumYSeed K (TropicalIntVec K)).mutateWord
        D.toTropical u
      change (s_u.y i j * (s_u.y k j ^ (s_u.B k i)⁺) ^ D.d k *
        addendumYDenom D.toTropical s_u.y k 1 j ^ (-s_u.B k i)).val = _
      simp only [TropicalInt.val_mul, TropicalInt.val_pow, TropicalInt.val_zpow,
        tropicalCMatrix_addendumYDenom_apply, tropicalCMatrix_apply, neg_one_mul, posPart_neg]
      ring
end GeneralizedMatrices

/-! ### 3. Fundamental $c$- and $g$-Vector Duality (`[Nak15, Prop. 3.14]`) -/

section FundamentalDuality
variable {K : Type*} [Fintype K] [DecidableEq K]

private lemma posPart_duality_int (A B : ℤ) :
    A⁺ * B⁺ - A⁻ * B⁻ - (-A)⁺ * B = B⁺ * A := by
  rw [posPart_neg]
  have hA := posPart_sub_negPart A
  have hB := posPart_sub_negPart B
  nlinarith [posPart_nonneg A, negPart_nonneg A, posPart_nonneg B, negPart_nonneg B]

/-- One-step preservation of the duality relation $G B = B^0 C^T$ (`[Nak15, Prop. 3.14]`). -/
theorem addendumGMatrixMutation_mul_generalizedMatrixMutation (d : K → ℕ)
    {G C B B₀ : Matrix K K ℤ} {k : K} (hBk : B k k = 0)
    (hdual : ∀ m r, ∑ j : K, G m j * B j r = ∑ l : K, B₀ m l * C r l) (m r : K) :
    ∑ j : K, addendumGMatrixMutation d G C B B₀ k m j * generalizedMatrixMutation d B k j r =
      ∑ l : K, B₀ m l * addendumCMatrixMutation d C B k r l := by
  obtain rfl | hrk := eq_or_ne r k
  · have hL : ∑ j : K, addendumGMatrixMutation d G C B B₀ r m j *
        generalizedMatrixMutation d B r j r = -(∑ j : K, G m j * B j r) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [generalizedMatrixMutation_apply_col]
      obtain rfl | hjk := eq_or_ne j r
      · simp [hBk]
      · simp [hjk]
    rw [hL, hdual m r, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by simp
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hdiag_term : addendumGMatrixMutation d G C B B₀ k m k *
        generalizedMatrixMutation d B k k r =
        G m k * B k r - (d k : ℤ) * B k r * (∑ j : K, (-B j k)⁺ * G m j) +
          (d k : ℤ) * B k r * (∑ l : K, B₀ m l * (-C k l)⁺) := by
      rw [addendumGMatrixMutation_apply, generalizedMatrixMutation_apply_row]
      simp only [↓reduceIte]; ring
    have herase_term : (∑ j ∈ Finset.univ.erase k,
        addendumGMatrixMutation d G C B B₀ k m j * generalizedMatrixMutation d B k j r) =
        (∑ j : K, G m j * B j r) - G m k * B k r +
          (d k : ℤ) * ∑ j : K, G m j * ((B j k)⁺ * (B k r)⁺ - (B j k)⁻ * (B k r)⁻) := by
      have hcongr : (∑ j ∈ Finset.univ.erase k,
          addendumGMatrixMutation d G C B B₀ k m j * generalizedMatrixMutation d B k j r) =
          ∑ j ∈ Finset.univ.erase k,
            (G m j * B j r + (d k : ℤ) *
              (G m j * ((B j k)⁺ * (B k r)⁺ - (B j k)⁻ * (B k r)⁻))) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk := Finset.ne_of_mem_erase hj
        rw [addendumGMatrixMutation_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hjk,
          generalizedMatrixMutation_apply_of_ne d B hjk hrk]; ring
      rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hfull1 : (∑ j ∈ Finset.univ.erase k, G m j * B j r) =
          (∑ j : K, G m j * B j r) - G m k * B k r := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]; ring
      have hfull2 : (∑ j ∈ Finset.univ.erase k,
          G m j * ((B j k)⁺ * (B k r)⁺ - (B j k)⁻ * (B k r)⁻)) =
          ∑ j : K, G m j * ((B j k)⁺ * (B k r)⁺ - (B j k)⁻ * (B k r)⁻) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]; simp [hBk]
      rw [hfull1, hfull2]
    rw [hdiag_term, herase_term]
    have hcomb : -( (d k : ℤ) * B k r * ∑ j : K, (-B j k)⁺ * G m j ) +
        (d k : ℤ) * ∑ j : K, G m j * ((B j k)⁺ * (B k r)⁺ - (B j k)⁻ * (B k r)⁻) =
        (d k : ℤ) * (B k r)⁺ * ∑ l : K, B₀ m l * C k l := by
      rw [← hdual m k, Finset.mul_sum, Finset.mul_sum, ← sub_eq_neg_add, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpt := posPart_duality_int (B j k) (B k r)
      calc (d k : ℤ) * (G m j * ((B j k)⁺ * (B k r)⁺ - (B j k)⁻ * (B k r)⁻)) -
            (d k : ℤ) * B k r * ((-B j k)⁺ * G m j)
          = (d k : ℤ) * G m j *
              ((B j k)⁺ * (B k r)⁺ - (B j k)⁻ * (B k r)⁻ - (-B j k)⁺ * B k r) := by ring
        _ = (d k : ℤ) * G m j * ((B k r)⁺ * B j k) := by rw [hpt]
        _ = (d k : ℤ) * (B k r)⁺ * (G m j * B j k) := by ring
    calc G m k * B k r - (d k : ℤ) * B k r * (∑ j : K, (-B j k)⁺ * G m j) +
          (d k : ℤ) * B k r * (∑ l : K, B₀ m l * (-C k l)⁺) +
          ((∑ j : K, G m j * B j r) - G m k * B k r +
            (d k : ℤ) * ∑ j : K, G m j * ((B j k)⁺ * (B k r)⁺ - (B j k)⁻ * (B k r)⁻))
        = (∑ j : K, G m j * B j r) +
            (-( (d k : ℤ) * B k r * ∑ j : K, (-B j k)⁺ * G m j ) +
              (d k : ℤ) * ∑ j : K, G m j * ((B j k)⁺ * (B k r)⁺ - (B j k)⁻ * (B k r)⁻)) +
            (d k : ℤ) * B k r * (∑ l : K, B₀ m l * (-C k l)⁺) := by ring
      _ = (∑ l : K, B₀ m l * C r l) + (d k : ℤ) * (B k r)⁺ * (∑ l : K, B₀ m l * C k l) +
            (d k : ℤ) * B k r * (∑ l : K, B₀ m l * (-C k l)⁺) := by rw [hdual m r, hcomb]
      _ = ∑ l : K, B₀ m l * addendumCMatrixMutation d C B k r l := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [addendumCMatrixMutation_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hrk]; ring

/-- Fundamental duality theorem $G_w B_w = B^0 C_w^T$ along every mutation word `w : List K`
(`24n2.tex`, lines 87–89; `[Nak15, Prop. 3.14]`). -/
theorem addendumGMatrix_mul_generalizedMatrixAtWord (d : K → ℕ) {B₀ : Matrix K K ℤ} {s : K → ℤ}
    (hskew : B₀.IsSkewSymmetrizer s) (w : List K) (m r : K) :
    ∑ j : K, addendumGMatrixAtWord d B₀ w m j * generalizedMatrixAtWord d B₀ w j r =
      ∑ l : K, B₀ m l * addendumCMatrixAtWord d B₀ w r l := by
  induction w using List.reverseRecOn generalizing m r with
  | nil => simp [Matrix.one_apply]
  | append_singleton u k ih =>
    rw [addendumGMatrixAtWord_append_singleton, generalizedMatrixAtWord_append_singleton,
      addendumCMatrixAtWord_append_singleton]
    exact addendumGMatrixMutation_mul_generalizedMatrixMutation d
      (generalizedMatrixAtWord_diag_eq_zero d hskew u k) ih m r
end FundamentalDuality

end Papers.arxiv_2406_07582
