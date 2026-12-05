module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Hoefnagel, Pierre-Alain Jacqmin, "A
   note on the atomicity of arithmeticity", arXiv:2401.06414, https://arxiv.org/abs/2401.06414v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06414.StrongMajority

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TFAE

/-!
# Regular Matrix Taxonomy, Atomicity of Arithmeticity, and Variety Triviality

This module formalizes Section 3 (`\section{The regular context}`) of Michael Hoefnagel and
Pierre-Alain Jacqmin, *"A note on the atomicity of arithmeticity"* (`arXiv:2401.06414`), proving:

- **Theorem 3.1** (`theorem: maj implies Mn`): in any regular category, the strong majority
  property $(M_n)$ for every $n \ge 3$ is equivalent to the majority property
  $(M_3) = \mathsf{Maj}$, so $\cdots \Leftrightarrow_{\mathsf{reg}} \mathsf{M}_{n+1}
  \Leftrightarrow_{\mathsf{reg}} \mathsf{M}_n \Leftrightarrow_{\mathsf{reg}} \cdots
  \Leftrightarrow_{\mathsf{reg}} \mathsf{M}_3$.
- **Corollary 3.2** (`corollary: implies Mal or is implied by Maj`): for every matrix property
  $\mathsf{M} \in \mathsf{matr}$, either $\mathsf{M} \Rightarrow_{\mathsf{reg}} \mathsf{Mal}$ or
  $\mathsf{Maj} \Rightarrow_{\mathsf{reg}} \mathsf{M}$, and these two implications are mutually
  exclusive.
- **Remark 3.3**: concrete finite-algebra counterexamples separating Janelidze (2006) matrix
  properties from Janelidze (2008) / Goursat-style properties (implication algebras are not
  Mal'tsev, while lattices are a majority category failing 3-permutability / Goursat).
- **Theorem 3.4** (`theorem: Ari implies every non trivial matrix`): for every non-trivial matrix
  $\mathsf{M} \in \mathsf{matr}$, $\mathsf{Ari} \Rightarrow_{\mathsf{reg}} \mathsf{M}$, so
  $\mathsf{mcreg}\{\mathsf{Ari}\}$ is the least non-trivial regular matrix class in
  $\mathsf{Mcreg}$.
- **Corollary 3.5**: seven-way characterization of trivial matrices via finitely complete
  categories, pointed finitely complete categories, regular categories, varieties of universal
  algebras ($x = y$), $\mathsf{Set}^{\mathrm{op}}$, $\mathsf{Set}_\ast^{\mathrm{op}}$, and
  $\mathsf{Bool}$.

## Main declarations

- `Papers.arxiv_2401_06414.pullback_factorisation_of_hasStrongMajorityProperty`: two-fold image
  pullback factorization criterion in a regular category satisfying $(M_n)$.
- `Papers.arxiv_2401_06414.isMajorityCategory_implies_hasStrongMajorityProperty`,
  `Papers.arxiv_2401_06414.majority_equivReg_strongMajorityMatrix`,
  `Papers.arxiv_2401_06414.strongMajorityMatrix_succ_equivReg`,
  `Papers.arxiv_2401_06414.strongMajorityMatrix_equivReg_mcreg`: Theorem 3.1.
- `Papers.arxiv_2401_06414.not_majority_impliesReg_maltsev`,
  `Papers.arxiv_2401_06414.impliesReg_mal_or_maj_impliesReg`,
  `Papers.arxiv_2401_06414.relMatrix_impliesReg_mal_or_maj_impliesReg`: Corollary 3.2.
- `Papers.arxiv_2401_06414.implicationAlgebra_not_difunctional`,
  `Papers.arxiv_2401_06414.chainFourLattice_not_threePermutable`: Remark 3.3 counterexamples.
- `Papers.arxiv_2401_06414.arithmetical_impliesReg_of_not_isTrivial`,
  `Papers.arxiv_2401_06414.relMatrix_arithmetical_impliesReg_of_not_isTrivial`,
  `Papers.arxiv_2401_06414.mcreg_arithmetical_least_nonTrivial`: Theorem 3.4.
- `Papers.arxiv_2401_06414.trivial_matrix_tfae`,
  `Papers.arxiv_2401_06414.relMatrix_trivial_tfae`: Corollary 3.5.

## Source correspondence

Formalizes Section 3 (`\section{The regular context}`) of `main.tex`
(`arXiv:2401.06414`):
- Theorem 3.1 (`\label{theorem: maj implies Mn}`, `main.tex:225-240`) ↔
  `pullback_factorisation_of_hasStrongMajorityProperty`,
  `isMajorityCategory_implies_hasStrongMajorityProperty`, `majority_equivReg_strongMajorityMatrix`,
  `strongMajorityMatrix_succ_equivReg`, `strongMajorityMatrix_equivReg_mcreg`
- Corollary 3.2 (`\label{corollary: implies Mal or is implied by Maj}`, `main.tex:242-250`) ↔
  `not_majority_impliesReg_maltsev`, `impliesReg_mal_or_maj_impliesReg`,
  `relMatrix_impliesReg_mal_or_maj_impliesReg`
- Remark 3.3 (`main.tex:252-254`) ↔ `implicationAlgebra_not_difunctional`,
  `chainFourLattice_not_threePermutable`
- Theorem 3.4 (`\label{theorem: Ari implies every non trivial matrix}`, `main.tex:259-277`) ↔
  `arithmetical_impliesReg_of_not_isTrivial`, `relMatrix_arithmetical_impliesReg_of_not_isTrivial`,
  `mcreg_arithmetical_least_nonTrivial`
- Corollary 3.5 (`main.tex:283-298`) ↔ `trivial_matrix_tfae`, `relMatrix_trivial_tfae`

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite FirstOrder FirstOrder.Language
open PaperLib PaperLib.CategoryTheory PaperLib.FirstOrder.Language
open PaperLib.FirstOrder.Language.Variety
open scoped BoolAlg

namespace Papers.arxiv_2401_06414

universe u v

/-! ### Theorem 3.1: Collapse of `(M_n)_{n ≥ 3}` to majority in regular categories -/

private abbrev PairIdx (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- **Pullback factorization lemma (Theorem 3.1)**: in a regular category `C` satisfying `(M_n)`
(`2 ≤ n`), for any monomorphism `r : R ⟶ ∏ᶜ X` and morphism `y : S ⟶ ∏ᶜ X`, if for every
`i < j` the two-fold projection `y ≫ piTwo X i j` factors through the monic part `m_{i,j}` of
the `(regular epi, mono)` factorization of `r ≫ piTwo X i j`, then `y` factors through `r`. -/
theorem pullback_factorisation_of_hasStrongMajorityProperty {n : ℕ} (hn : 2 ≤ n)
    {C : Type u} [Category.{v} C] [Regular C] (hMn : HasStrongMajorityProperty n C)
    {X : Fin n → C} {R : C} (r : R ⟶ ∏ᶜ X) [Mono r] {S : C} (y : S ⟶ ∏ᶜ X)
    (hy : ∀ (i j : Fin n), i < j →
      FactorsThrough (y ≫ piTwo X i j)
        (Regular.strongEpiMonoFactorisation (r ≫ piTwo X i j)).m) :
    FactorsThrough y r := by
  let fac (p : PairIdx n) := Regular.strongEpiMonoFactorisation (r ≫ piTwo X p.1.1 p.1.2)
  let e (p : PairIdx n) : R ⟶ (fac p).I := (fac p).e
  let m (p : PairIdx n) : (fac p).I ⟶ X p.1.1 ⨯ X p.1.2 := (fac p).m
  let A := ∏ᶜ fun p : PairIdx n ↦ (fac p).I
  let B := ∏ᶜ fun p : PairIdx n ↦ X p.1.1 ⨯ X p.1.2
  let mProd : A ⟶ B :=
    Pi.lift fun p : PairIdx n ↦ Pi.π (fun p : PairIdx n ↦ (fac p).I) p ≫ m p
  let piProd : (∏ᶜ X) ⟶ B := Pi.lift fun p : PairIdx n ↦ piTwo X p.1.1 p.1.2
  have hmProd : Mono mProd := ⟨fun {W} h₁ h₂ hEq ↦ by
    apply Pi.hom_ext
    intro p
    have hp := congrArg (· ≫ Pi.π (fun p : PairIdx n ↦ X p.1.1 ⨯ X p.1.2) p) hEq
    simp only [mProd, Category.assoc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app] at hp
    rw [← Category.assoc, ← Category.assoc] at hp
    exact (cancel_mono (m p)).mp hp⟩
  let P := pullback piProd mProd
  let pX : P ⟶ ∏ᶜ X := pullback.fst piProd mProd
  let pA : P ⟶ A := pullback.snd piProd mProd
  have hpX : Mono pX := ⟨fun {W} h₁ h₂ hEq ↦ by
    apply pullback.hom_ext hEq
    apply (cancel_mono mProd).mp
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc, hEq,
      Category.assoc]⟩
  have hcomp_comm : r ≫ piProd = (Pi.lift fun p : PairIdx n ↦ e p) ≫ mProd := by
    apply Pi.hom_ext
    intro p
    simp [piProd, mProd, e, m, (fac p).fac]
  let c : R ⟶ P := pullback.lift r (Pi.lift fun p : PairIdx n ↦ e p) hcomp_comm
  have hc_pX : c ≫ pX = r := pullback.lift_fst _ _ _
  have hc : Mono c := ⟨fun {W} h₁ h₂ hEq ↦
    (cancel_mono r).mp (by rw [← hc_pX, ← Category.assoc, hEq, Category.assoc])⟩
  let Qp (p : PairIdx n) := pullback (pA ≫ Pi.π (fun p : PairIdx n ↦ (fac p).I) p) (e p)
  let αp (p : PairIdx n) : Qp p ⟶ P :=
    pullback.fst (pA ≫ Pi.π (fun p : PairIdx n ↦ (fac p).I) p) (e p)
  let βp (p : PairIdx n) : Qp p ⟶ R :=
    pullback.snd (pA ≫ Pi.π (fun p : PairIdx n ↦ (fac p).I) p) (e p)
  have hαp_reg (p : PairIdx n) : IsRegularEpi (αp p) := by
    have : IsRegularEpi (e p) := inferInstanceAs (IsRegularEpi (fac p).e)
    exact inferInstance
  obtain ⟨Q, α₀, _, hα₀_strong, hα₀_fac⟩ :=
    Regular.exists_strongEpi_factorsThrough_finset
      (Finset.univ : Finset (PairIdx n)) αp (fun p _ ↦ hαp_reg p)
  choose up hup using fun p : PairIdx n ↦
    (factorsThrough_iff _ _).mp (hα₀_fac p (Finset.mem_univ p))
  have hα₀_proj : FactorsThrough (α₀ ≫ pX) r := by
    refine ((hasStrongMajorityProperty_iff_lt n hn C).mp hMn) r (α₀ ≫ pX) fun i j hij ↦ ?_
    let p : PairIdx n := ⟨(i, j), hij⟩
    refine ⟨up p ≫ βp p, ?_⟩
    have hcond := pullback.condition (f := pA ≫ Pi.π (fun p : PairIdx n ↦ (fac p).I) p) (g := e p)
    have hpb := congrArg (· ≫ Pi.π (fun p : PairIdx n ↦ X p.1.1 ⨯ X p.1.2) p)
      (pullback.condition (f := piProd) (g := mProd))
    simp only [piProd, mProd, Category.assoc, limit.lift_π, Fan.mk_pt, Fan.mk_π_app] at hpb
    calc (up p ≫ βp p) ≫ r ≫ piTwo X i j
        = up p ≫ βp p ≫ (e p ≫ m p) := by
          simp only [e, m, fac, p, (fac p).fac, Category.assoc]
      _ = up p ≫ (βp p ≫ e p) ≫ m p := by simp only [Category.assoc]
      _ = up p ≫ (αp p ≫ pA ≫ Pi.π (fun p : PairIdx n ↦ (fac p).I) p) ≫ m p := by
          rw [← hcond]
      _ = (up p ≫ αp p) ≫ pA ≫ Pi.π (fun p : PairIdx n ↦ (fac p).I) p ≫ m p := by
          simp only [Category.assoc]
      _ = α₀ ≫ pX ≫ piTwo X i j := by
          rw [hup p]
          dsimp only [pX, pA]
          rw [← hpb]
      _ = (α₀ ≫ pX) ≫ piTwo X i j := by simp only [Category.assoc]
  obtain ⟨w, hw⟩ := (factorsThrough_iff _ _).mp hα₀_proj
  have hwc : FactorsThrough α₀ c := ⟨w, (cancel_mono pX).mp (by
    rw [Category.assoc, hc_pX, hw])⟩
  have hid_c : FactorsThrough (𝟙 P) c := by
    have h' : FactorsThrough (α₀ ≫ 𝟙 P) c := by rwa [Category.comp_id]
    exact h'.of_strongEpi_comp α₀
  obtain ⟨s, hs⟩ := (factorsThrough_iff _ _).mp hid_c
  choose fy hfy using fun p : PairIdx n ↦ (factorsThrough_iff _ _).mp (hy p.1.1 p.1.2 p.2)
  have hy_comm : y ≫ piProd = (Pi.lift fy) ≫ mProd := by
    apply Pi.hom_ext
    intro p
    have h1 : (y ≫ piProd) ≫ Pi.π (fun q : PairIdx n ↦ X q.1.1 ⨯ X q.1.2) p =
        y ≫ piTwo X p.1.1 p.1.2 := by
      rw [Category.assoc]
      exact congrArg (y ≫ ·)
        (limit.lift_π (Fan.mk (∏ᶜ X) fun (q : PairIdx n) ↦ piTwo X q.1.1 q.1.2) ⟨p⟩)
    have h2 : ((Pi.lift fy) ≫ mProd) ≫ Pi.π (fun q : PairIdx n ↦ X q.1.1 ⨯ X q.1.2) p =
        fy p ≫ m p := by
      rw [Category.assoc,
        limit.lift_π (Fan.mk A fun (q : PairIdx n) ↦ Pi.π (fun q ↦ (fac q).I) q ≫ m q) ⟨p⟩]
      dsimp only [Fan.mk_pt, Fan.mk_π_app]
      rw [← Category.assoc, limit.lift_π (Fan.mk S fy) ⟨p⟩]
      rfl
    exact h1.trans ((hfy p).symm.trans h2.symm)
  let z : S ⟶ P := pullback.lift y (Pi.lift fy) hy_comm
  refine ⟨z ≫ s, ?_⟩
  calc (z ≫ s) ≫ r
      = z ≫ s ≫ (c ≫ pX) := by rw [← hc_pX, Category.assoc]
    _ = z ≫ (s ≫ c) ≫ pX := by simp only [Category.assoc]
    _ = z ≫ pX := by rw [hs, Category.id_comp]
    _ = y := pullback.lift_fst _ _ _

private theorem hasStrongMajorityProperty_three_of_isMajorityCategory
    {C : Type u} [Category.{v} C] [HasFiniteLimits C] (hMaj : IsMajorityCategory C) :
    HasStrongMajorityProperty 3 C := by
  rw [hasStrongMajorityProperty_iff_holdsIn (by omega) C, strongMajorityMatrix_three_eq_majority]
  exact (isMajorityCategory_iff C).mp hMaj

private theorem hasStrongMajorityProperty_succ_of_isMajorityCategory
    {C : Type u} [Category.{v} C] [Regular C] (hMaj : IsMajorityCategory C)
    {n : ℕ} (hn : 3 ≤ n) (ih : HasStrongMajorityProperty n C) :
    HasStrongMajorityProperty (n + 1) C := by
  rw [hasStrongMajorityProperty_iff_lt (n + 1) (by omega) C]
  intro X R r _ S y hij
  let i₂ : Fin (n + 1) := ⟨n - 1, by omega⟩
  let i₃ : Fin (n + 1) := Fin.last n
  let lastN : Fin n := ⟨n - 1, by omega⟩
  let Y : Fin n → C := fun k ↦
    if hk : k.1 < n - 1 then X k.castSucc else (X i₂ ⨯ X i₃)
  have hY_lt {k : Fin n} (hk : k.1 < n - 1) : Y k = X k.castSucc :=
    dite_eq_left hk
  have hY_last : Y lastN = (X i₂ ⨯ X i₃) :=
    dite_eq_right (by dsimp only [lastN]; omega)
  let φHom : (∏ᶜ X) ⟶ (∏ᶜ Y) := Pi.lift fun k : Fin n ↦
    if hk : k.1 < n - 1 then
      Pi.π X k.castSucc ≫ eqToHom (hY_lt hk).symm
    else
      piTwo X i₂ i₃ ≫ eqToHom (by
        have hkl : k = lastN := Fin.ext (by dsimp only [lastN]; omega)
        rw [hkl, hY_last])
  let φInv : (∏ᶜ Y) ⟶ (∏ᶜ X) := Pi.lift fun l : Fin (n + 1) ↦
    if hl : l.1 < n - 1 then
      Pi.π Y ⟨l.1, by omega⟩ ≫ eqToHom (by
        have hk : (⟨l.1, by omega⟩ : Fin n).1 < n - 1 := hl
        exact (hY_lt hk).trans (congrArg X (Fin.ext rfl)))
    else if hl' : l.1 = n - 1 then
      Pi.π Y lastN ≫ eqToHom hY_last ≫ Limits.prod.fst ≫
        eqToHom (congrArg X (Fin.ext (by dsimp only [i₂]; omega)))
    else
      Pi.π Y lastN ≫ eqToHom hY_last ≫ Limits.prod.snd ≫
        eqToHom (congrArg X (Fin.ext (by simp [i₃, Fin.val_last]; omega)))
  have hφ_hom_inv : φHom ≫ φInv = 𝟙 (∏ᶜ X) := by
    apply Pi.hom_ext
    intro l
    by_cases hl : l.1 < n - 1
    · simp [φHom, φInv, hl]
    · by_cases hl' : l.1 = n - 1
      · have hnl : ¬ lastN.1 < n - 1 := by simp [lastN]
        have hli : i₂ = l := Fin.ext (by simp [i₂]; omega)
        subst hli
        simp [φHom, φInv, hl', hnl]
      · have hnl : ¬ lastN.1 < n - 1 := by simp [lastN]
        have hli : i₃ = l := Fin.ext (by simp [i₃, Fin.val_last]; omega)
        subst hli
        simp [φHom, φInv, hl, hl', hnl]
  have hφ_inv_hom : φInv ≫ φHom = 𝟙 (∏ᶜ Y) := by
    apply Pi.hom_ext
    intro k
    by_cases hk : k.1 < n - 1
    · simp [φHom, φInv, hk]
    · have hkl : k = lastN := Fin.ext (by simp [lastN]; omega)
      subst hkl
      apply (cancel_mono (eqToHom hY_last)).mp
      have hn1 : ¬ n < n - 1 := by omega
      have hn2 : ¬ n = n - 1 := by omega
      apply Limits.prod.hom_ext
      · calc (((φInv ≫ φHom) ≫ Pi.π Y lastN) ≫ eqToHom hY_last) ≫ Limits.prod.fst
            = φInv ≫ (φHom ≫ Pi.π Y lastN) ≫ eqToHom hY_last ≫ Limits.prod.fst := by
                simp only [Category.assoc]
          _ = φInv ≫ (piTwo X i₂ i₃ ≫ eqToHom (by simp [Y, hk])) ≫
                eqToHom hY_last ≫ Limits.prod.fst := by
                simp only [φHom, limit.lift_π, Fan.mk_pt, Fan.mk_π_app, dite_eq_right hk]
          _ = φInv ≫ Pi.π X i₂ := by
                simp [piTwo_comp_fst]
          _ = Pi.π Y lastN ≫ eqToHom hY_last ≫ Limits.prod.fst := by
                simp [φInv, i₂, lastN]
          _ = ((𝟙 (∏ᶜ Y) ≫ Pi.π Y lastN) ≫ eqToHom hY_last) ≫ Limits.prod.fst := by
                simp only [Category.id_comp, Category.assoc]
      · calc (((φInv ≫ φHom) ≫ Pi.π Y lastN) ≫ eqToHom hY_last) ≫ Limits.prod.snd
            = φInv ≫ (φHom ≫ Pi.π Y lastN) ≫ eqToHom hY_last ≫ Limits.prod.snd := by
                simp only [Category.assoc]
          _ = φInv ≫ (piTwo X i₂ i₃ ≫ eqToHom (by simp [Y, hk])) ≫
                eqToHom hY_last ≫ Limits.prod.snd := by
                simp only [φHom, limit.lift_π, Fan.mk_pt, Fan.mk_π_app, dite_eq_right hk]
          _ = φInv ≫ Pi.π X i₃ := by
                simp [piTwo_comp_snd]
          _ = Pi.π Y lastN ≫ eqToHom hY_last ≫ Limits.prod.snd := by
                simp [φInv, i₃, lastN, Fin.val_last, hn1, hn2]
          _ = ((𝟙 (∏ᶜ Y) ≫ Pi.π Y lastN) ≫ eqToHom hY_last) ≫ Limits.prod.snd := by
                simp only [Category.id_comp, Category.assoc]
  have hφMono : Mono φHom := ⟨fun {W} f₁ f₂ hEq ↦ by
    calc f₁ = f₁ ≫ (φHom ≫ φInv) := by rw [hφ_hom_inv, Category.comp_id]
      _ = (f₁ ≫ φHom) ≫ φInv := by simp only [Category.assoc]
      _ = (f₂ ≫ φHom) ≫ φInv := by rw [hEq]
      _ = f₂ := by rw [Category.assoc, hφ_hom_inv, Category.comp_id]⟩
  let r' : R ⟶ ∏ᶜ Y := r ≫ φHom
  let y' : S ⟶ ∏ᶜ Y := y ≫ φHom
  suffices h' : FactorsThrough y' r' by
    exact (factorsThrough_comp_mono_iff φHom).mp h'
  refine pullback_factorisation_of_hasStrongMajorityProperty (by omega) ih r' y' fun a b hab ↦ ?_
  have ha_lt : a.1 < n - 1 := by omega
  by_cases hb_lt : b.1 < n - 1
  · have hpi : φHom ≫ piTwo Y a b =
        piTwo X a.castSucc b.castSucc ≫
          Limits.prod.map (eqToHom (hY_lt ha_lt).symm) (eqToHom (hY_lt hb_lt).symm) := by
      ext <;> simp [φHom, ha_lt, hb_lt, piTwo_def]
    have habX : a.castSucc < b.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hab
    obtain ⟨u, hu⟩ := (factorsThrough_iff _ _).mp (hij a.castSucc b.castSucc habX)
    let facab := Regular.strongEpiMonoFactorisation (r' ≫ piTwo Y a b)
    have hfacab : facab.e ≫ facab.m = r' ≫ piTwo Y a b := facab.fac
    have hcomp : y' ≫ piTwo Y a b = (u ≫ facab.e) ≫ facab.m := by
      calc y' ≫ piTwo Y a b
          = y ≫ (φHom ≫ piTwo Y a b) := by simp only [y', Category.assoc]
        _ = (y ≫ piTwo X a.castSucc b.castSucc) ≫
              Limits.prod.map (eqToHom (hY_lt ha_lt).symm) (eqToHom (hY_lt hb_lt).symm) := by
            rw [hpi, Category.assoc]
        _ = (u ≫ r ≫ piTwo X a.castSucc b.castSucc) ≫
              Limits.prod.map (eqToHom (hY_lt ha_lt).symm) (eqToHom (hY_lt hb_lt).symm) := by
            rw [hu]
        _ = u ≫ r ≫ (φHom ≫ piTwo Y a b) := by rw [hpi, Category.assoc, Category.assoc]
        _ = u ≫ (r' ≫ piTwo Y a b) := by simp only [r', Category.assoc]
        _ = u ≫ (facab.e ≫ facab.m) := by simp only [hfacab]
        _ = (u ≫ facab.e) ≫ facab.m := by simp only [Category.assoc]
    exact ⟨u ≫ facab.e, hcomp.symm⟩
  · have hb_eq : b = lastN := Fin.ext (by simp [lastN]; omega)
    subst hb_eq
    let i₁ : Fin (n + 1) := a.castSucc
    let idx3 : Fin 3 → Fin (n + 1) := fun t ↦
      match t with
      | 0 => i₁
      | 1 => i₂
      | 2 => i₃
    let Z : Fin 3 → C := fun t ↦ X (idx3 t)
    let proj3 : (∏ᶜ X) ⟶ ∏ᶜ Z := Pi.lift fun t : Fin 3 ↦ Pi.π X (idx3 t)
    let r₀ : R ⟶ ∏ᶜ Z := r ≫ proj3
    let y₀ : S ⟶ ∏ᶜ Z := y ≫ proj3
    let fac₀ := Regular.strongEpiMonoFactorisation r₀
    have hfac₀ : fac₀.e ≫ fac₀.m = r₀ := fac₀.fac
    have hy₀_m₀ : FactorsThrough y₀ fac₀.m := by
      refine (hasStrongMajorityProperty_three_of_isMajorityCategory hMaj) fac₀.m y₀ fun u v ↦ ?_
      have huv_case : ∀ {p q : Fin 3} (hpq : p < q),
          FactorsThrough (y₀ ≫ piTwo Z p q) (fac₀.m ≫ piTwo Z p q) := by
        intro p q hpq
        have hltX : idx3 p < idx3 q := by
          fin_cases p <;> fin_cases q <;> simp at hpq <;>
            simp [Fin.lt_def, idx3, i₁, i₂, i₃, ha_lt]; omega
        obtain ⟨w, hw⟩ := (factorsThrough_iff _ _).mp (hij (idx3 p) (idx3 q) hltX)
        refine ⟨w ≫ fac₀.e, ?_⟩
        rw [Category.assoc, ← Category.assoc fac₀.e, hfac₀]
        ext
        · simp only [r₀, y₀, proj3, Category.assoc, piTwo_comp_fst]
          have hw' : (w ≫ r ≫ piTwo X (idx3 p) (idx3 q)) ≫ Limits.prod.fst =
              (y ≫ piTwo X (idx3 p) (idx3 q)) ≫ Limits.prod.fst :=
            congrArg (· ≫ Limits.prod.fst) hw
          simpa [piTwo_comp_fst, Category.assoc] using hw'
        · simp only [r₀, y₀, proj3, Category.assoc, piTwo_comp_snd]
          have hw' : (w ≫ r ≫ piTwo X (idx3 p) (idx3 q)) ≫ Limits.prod.snd =
              (y ≫ piTwo X (idx3 p) (idx3 q)) ≫ Limits.prod.snd :=
            congrArg (· ≫ Limits.prod.snd) hw
          simpa [piTwo_comp_snd, Category.assoc] using hw'
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact huv_case hlt
      · have hne : ∃ w : Fin 3, w ≠ u := by
          fin_cases u
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨0, by decide⟩
        obtain ⟨w, hw⟩ := hne
        rcases lt_or_gt_of_ne hw with hwu | huw
        · exact factorsThrough_piTwo_diag (factorsThrough_piTwo_symm (huv_case hwu))
        · exact factorsThrough_piTwo_diag (huv_case huw)
      · exact factorsThrough_piTwo_symm (huv_case hgt)
    obtain ⟨w₀, hw₀⟩ := (factorsThrough_iff _ _).mp hy₀_m₀
    let Q := pullback w₀ fac₀.e
    let α : Q ⟶ S := pullback.fst w₀ fac₀.e
    let β : Q ⟶ R := pullback.snd w₀ fac₀.e
    have hα_reg : IsRegularEpi α := by
      have : IsRegularEpi fac₀.e := inferInstanceAs (IsRegularEpi fac₀.e)
      exact inferInstance
    let pack : (∏ᶜ Z) ⟶ Y a ⨯ Y lastN :=
      Limits.prod.lift
        (Pi.π Z 0 ≫ eqToHom (hY_lt ha_lt).symm)
        (Limits.prod.lift (Pi.π Z 1) (Pi.π Z 2) ≫ eqToHom hY_last.symm)
    have hpack : proj3 ≫ pack = φHom ≫ piTwo Y a lastN := by
      have hk : ¬ lastN.1 < n - 1 := by simp [lastN]
      apply Limits.prod.hom_ext
      · simp [proj3, pack, φHom, idx3, i₁, ha_lt]
      · calc (proj3 ≫ pack) ≫ Limits.prod.snd
            = proj3 ≫ (pack ≫ Limits.prod.snd) := by simp only [Category.assoc]
          _ = proj3 ≫ Limits.prod.lift (Pi.π Z 1) (Pi.π Z 2) ≫ eqToHom hY_last.symm := by
                simp only [pack, Limits.prod.lift_snd]
          _ = (proj3 ≫ Limits.prod.lift (Pi.π Z 1) (Pi.π Z 2)) ≫ eqToHom hY_last.symm := by
                simp only [Category.assoc]
          _ = Limits.prod.lift (Pi.π X i₂) (Pi.π X i₃) ≫ eqToHom hY_last.symm := by
                congr 1
                apply Limits.prod.hom_ext
                · simp [proj3, Z, idx3]
                · simp [proj3, Z, idx3]
          _ = (φHom ≫ piTwo Y a lastN) ≫ Limits.prod.snd := by
                simp [φHom, hk, piTwo_def]
    let facab := Regular.strongEpiMonoFactorisation (r' ≫ piTwo Y a lastN)
    have hfacab : facab.e ≫ facab.m = r' ≫ piTwo Y a lastN := facab.fac
    have hα_fac : FactorsThrough (α ≫ (y' ≫ piTwo Y a lastN)) facab.m := by
      refine ⟨β ≫ facab.e, ?_⟩
      calc (β ≫ facab.e) ≫ facab.m
          = β ≫ (r' ≫ piTwo Y a lastN) := by rw [Category.assoc, hfacab]
        _ = β ≫ r ≫ (φHom ≫ piTwo Y a lastN) := by simp only [r', Category.assoc]
        _ = (β ≫ r₀) ≫ pack := by rw [← hpack]; simp only [r₀, Category.assoc]
        _ = β ≫ (fac₀.e ≫ fac₀.m) ≫ pack := by simp only [hfac₀, Category.assoc]
        _ = (β ≫ fac₀.e) ≫ fac₀.m ≫ pack := by simp only [Category.assoc]
        _ = (α ≫ w₀) ≫ fac₀.m ≫ pack := by rw [pullback.condition]
        _ = α ≫ (w₀ ≫ fac₀.m) ≫ pack := by simp only [Category.assoc]
        _ = α ≫ y₀ ≫ pack := by rw [hw₀]
        _ = α ≫ y ≫ (proj3 ≫ pack) := by simp only [y₀, Category.assoc]
        _ = α ≫ (y' ≫ piTwo Y a lastN) := by rw [hpack]; simp only [y', Category.assoc]
    exact hα_fac.of_strongEpi_comp α

/-- **Theorem 3.1** (`theorem: maj implies Mn`): for every integer `n ≥ 3`, every regular
majority category `C` satisfies the strong majority property `(M_n)`. -/
theorem isMajorityCategory_implies_hasStrongMajorityProperty {n : ℕ} (hn : 3 ≤ n)
    (C : Type u) [Category.{v} C] [Regular C] (hMaj : IsMajorityCategory C) :
    HasStrongMajorityProperty n C := by
  induction n, hn using Nat.le_induction with
  | base => exact hasStrongMajorityProperty_three_of_isMajorityCategory hMaj
  | succ k hk ih => exact hasStrongMajorityProperty_succ_of_isMajorityCategory hMaj hk ih

/-- **Theorem 3.1**: for every integer `n ≥ 3`, the majority matrix $\mathsf{Maj}$ is
$\mathrm{reg}$-equivalent to $\mathsf{M}_n$. -/
theorem majority_equivReg_strongMajorityMatrix {n : ℕ} (hn : 3 ≤ n) :
    ExtendedMatrix.majority.EquivReg.{u} (strongMajorityMatrix n) := by
  refine ⟨fun C _ _ hMaj ↦ ?_, ?_⟩
  · rw [← hasStrongMajorityProperty_iff_holdsIn hn C]
    exact isMajorityCategory_implies_hasStrongMajorityProperty hn C
      ((isMajorityCategory_iff C).mpr hMaj)
  · rw [← strongMajorityMatrix_three_eq_majority]
    induction n, hn using Nat.le_induction with
    | base => exact ExtendedMatrix.ImpliesReg.refl _
    | succ k hk ih =>
      exact (strongMajorityMatrix_succ_impliesLex hk).impliesReg.trans ih

/-- **Theorem 3.1**: for every integer `n ≥ 3`, $\mathsf{M}_{n+1} \Leftrightarrow_{\mathrm{reg}}
\mathsf{M}_n$. -/
theorem strongMajorityMatrix_succ_equivReg {n : ℕ} (hn : 3 ≤ n) :
    (strongMajorityMatrix (n + 1)).EquivReg.{u} (strongMajorityMatrix n) :=
  (majority_equivReg_strongMajorityMatrix (by omega)).symm.trans
    (majority_equivReg_strongMajorityMatrix hn)

/-- **Theorem 3.1** (in `Mcreg`): for every integer `n ≥ 3`,
$\mathrm{mcreg}\{\mathsf{M}_n\} = \mathrm{mcreg}\{\mathsf{Maj}\}$. -/
theorem strongMajorityMatrix_equivReg_mcreg {n : ℕ} (hn : 3 ≤ n) :
    mcreg.{u} (RelMatrix.ofExtended (by omega : 0 < n) (strongMajorityMatrix n)) =
      mcreg.{u} RelMatrix.majority := by
  rw [mcreg_eq_mcreg_iff, RelMatrix.equivReg_iff]
  exact (majority_equivReg_strongMajorityMatrix hn).symm

/-! ### Corollary 3.2: Regular dichotomy between `M ⇒_reg Mal` and `Maj ⇒_reg M` -/

/-- $\mathsf{Maj} \not\Rightarrow_{\mathrm{reg}} \mathsf{Mal}$, witnessed by the variety of
majority algebras (`FirstOrder.Language.majorityVarietyObj`). -/
theorem not_majority_impliesReg_maltsev :
    ¬ ExtendedMatrix.majority.ImpliesReg.{u} ExtendedMatrix.maltsev := by
  intro hImp
  obtain ⟨C, _, _, hMaj, hNotMal⟩ := exists_regular_isMajorityCategory_not_isMaltsevCategory.{u}
  exact hNotMal.1 ((isMaltsevCategory_iff C).mpr
    (hImp C ((isMajorityCategory_iff C).mp hMaj)))

private theorem oneRow_isTrivial_or_isAntiTrivial {m k : ℕ} (M : ExtendedMatrix 1 m k) :
    M.IsTrivial.{u} ∨ M.IsAntiTrivial.{u} := by
  by_cases hex : ∃ j : Fin m, M.left 0 j = M.right 0
  · obtain ⟨j, hj⟩ := hex
    refine Or.inr ((M.isAntiTrivial_iff_hasRightColInLeft).mpr ⟨j, fun i ↦ ?_⟩)
    fin_cases i
    exact hj
  · push Not at hex
    refine Or.inl ((M.isTrivial_iff_not_isBoolNonTrivial).mpr fun hBool ↦ ?_)
    have hw := hBool 0 0 (fun _ ↦ false) (fun v ↦ decide (v = M.right 0)) fun j ↦ by
      simp [hex j]
    simp at hw

/-- **Corollary 3.2** (`corollary: implies Mal or is implied by Maj`): for any matrix
`M : ExtendedMatrix n m k` (`0 < n`), either `M ⇒_reg Mal` or `Maj ⇒_reg M`, and these two
implications cannot hold simultaneously. -/
theorem impliesReg_mal_or_maj_impliesReg {n m k : ℕ} (hn : 0 < n) (M : ExtendedMatrix n m k) :
    (M.ImpliesReg.{u} ExtendedMatrix.maltsev ∨ ExtendedMatrix.majority.ImpliesReg.{u} M) ∧
      ¬ (M.ImpliesReg.{u} ExtendedMatrix.maltsev ∧ ExtendedMatrix.majority.ImpliesReg.{u} M) := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ not_majority_impliesReg_maltsev.{u} (h2.trans h1)⟩
  rcases le_or_gt n 2 with hle2 | hgt2
  · interval_cases n
    · rcases oneRow_isTrivial_or_isAntiTrivial.{u} M with hTriv | hAnti
      · refine Or.inl fun C _ _ hC ↦ ?_
        have : Quiver.IsThin C := hTriv.isThin C hC
        exact ExtendedMatrix.maltsev.holdsIn_of_isThin (by decide) C
      · exact Or.inr fun C _ _ _ ↦ hAnti.holdsIn C
    · rcases M.twoRow_trichotomy.{u} with hTriv | hAnti | hEquiv
      · refine Or.inl fun C _ _ hC ↦ ?_
        have : Quiver.IsThin C := hTriv.isThin C hC
        exact ExtendedMatrix.maltsev.holdsIn_of_isThin (by decide) C
      · exact Or.inr fun C _ _ _ ↦ hAnti.holdsIn C
      · exact Or.inl hEquiv.1.impliesReg
  · obtain ⟨hOr, _⟩ := mal_or_strongMajority_impliesLex.{u} (by omega) M
    rcases hOr with hMal | hMn
    · exact Or.inl hMal.impliesReg
    · exact Or.inr ((majority_equivReg_strongMajorityMatrix.{u} (by omega)).1.trans hMn.impliesReg)

/-- **Corollary 3.2** (for bundled `RelMatrix`): for any `M : RelMatrix`, either
`M ⇒_reg Mal` or `Maj ⇒_reg M`, and these two implications cannot hold simultaneously. -/
theorem relMatrix_impliesReg_mal_or_maj_impliesReg (M : RelMatrix) :
    (M.ImpliesReg.{u} RelMatrix.maltsev ∨ RelMatrix.majority.ImpliesReg.{u} M) ∧
      ¬ (M.ImpliesReg.{u} RelMatrix.maltsev ∧ RelMatrix.majority.ImpliesReg.{u} M) :=
  impliesReg_mal_or_maj_impliesReg.{u} M.rows_pos M.matrix

/-! ### Remark 3.3: Concrete counterexamples separating Janelidze (2006) and (2008) / Goursat -/

/-- Implication operation $x \cdot y = x \Rightarrow y$ on the two-element implication algebra
`Bool`. -/
def impOp (x y : Bool) : Bool := !x || y

/-- Implication operation on the three-element implication algebra `Fin 3` (`2` is top, `0` and `1`
are incomparable atoms with `0 · 1 = 1`, `1 · 0 = 0`, `x · x = 2`, `x · 2 = 2`, `2 · x = x`). -/
def impOpThree (x y : Fin 3) : Fin 3 := if x == y || y == 2 then 2 else y

/-- Verification of the three implication-algebra axioms `(x·y)·x = x`, `(x·y)·y = (y·x)·x`,
and `x·(y·z) = y·(x·z)` on `Bool` and `Fin 3`. -/
theorem impOp_axioms (x y z : Bool) (a b c : Fin 3) :
    (impOp (impOp x y) x = x ∧
      impOp (impOp x y) y = impOp (impOp y x) x ∧
      impOp x (impOp y z) = impOp y (impOp x z)) ∧
    (impOpThree (impOpThree a b) a = a ∧
      impOpThree (impOpThree a b) b = impOpThree (impOpThree b a) a ∧
      impOpThree a (impOpThree b c) = impOpThree b (impOpThree a c)) := by
  revert x y z a b c; decide

/-- **Remark 3.3 (first counterexample)**: on the three-element implication algebra `Fin 3`
equipped with `impOpThree`, the reflexive relation
$R = \Delta \cup (\{2\} \times \mathrm{Fin}\,3) \cup (\mathrm{Fin}\,3 \times \{2\})$
is a subalgebra of `Fin 3 × Fin 3` that is NOT difunctional (`(0,2), (2,2), (2,1) ∈ R` while
`(0,1) ∉ R`), witnessing that the regular Goursat category of implication algebras is not a
Mal'tsev category. -/
theorem implicationAlgebra_not_difunctional :
    let R : Fin 3 → Fin 3 → Prop := fun a b ↦ a == b || a == 2 || b == 2
    (∀ a, R a a) ∧
      (∀ a₁ b₁ a₂ b₂, R a₁ b₁ → R a₂ b₂ → R (impOpThree a₁ a₂) (impOpThree b₁ b₂)) ∧
      ¬ (∀ x₁ x₂ y₁ y₂, R x₁ y₁ → R x₂ y₁ → R x₂ y₂ → R x₁ y₂) := by
  dsimp only
  refine ⟨by decide, by decide, fun hDif ↦ ?_⟩
  have h01 := hDif 0 2 2 1 (by decide) (by decide) (by decide)
  revert h01; decide

/-- **Remark 3.3 (second counterexample)**: on the four-element chain lattice
$0 < 1 < 2 < 3$ (`Fin 4` with `min` and `max`), the congruences $\theta_1$ (partitioning
$\{0,1\} \sqcup \{2,3\}$) and $\theta_2$ (partitioning $\{0\} \sqcup \{1,2\} \sqcup \{3\}$) are
reflexive sublattices of `Fin 4 × Fin 4` failing 3-permutability
($(0,3) \in \theta_1 \circ \theta_2 \circ \theta_1$ while
$(0,3) \notin \theta_2 \circ \theta_1 \circ \theta_2$), witnessing that the majority category of
lattices is not a Goursat category. -/
theorem chainFourLattice_not_threePermutable :
    let θ₁ : Fin 4 → Fin 4 → Prop := fun a b ↦ a.1 / 2 == b.1 / 2
    let θ₂ : Fin 4 → Fin 4 → Prop := fun a b ↦ a == b || (a == 1 && b == 2) || (a == 2 && b == 1)
    (∀ a, θ₁ a a) ∧ (∀ a, θ₂ a a) ∧
      (∀ a₁ b₁ a₂ b₂, θ₁ a₁ b₁ → θ₁ a₂ b₂ →
        θ₁ (min a₁ a₂) (min b₁ b₂) ∧ θ₁ (max a₁ a₂) (max b₁ b₂)) ∧
      (∀ a₁ b₁ a₂ b₂, θ₂ a₁ b₁ → θ₂ a₂ b₂ →
        θ₂ (min a₁ a₂) (min b₁ b₂) ∧ θ₂ (max a₁ a₂) (max b₁ b₂)) ∧
      (∃ x y, θ₁ 0 x ∧ θ₂ x y ∧ θ₁ y 3) ∧
      ¬ (∃ x y, θ₂ 0 x ∧ θ₁ x y ∧ θ₂ y 3) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, ⟨1, 2, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨x, y, h1, h2, h3⟩
  revert x y h1 h2 h3; decide

/-! ### Theorem 3.4: Atomicity of arithmeticity in the regular context -/

/-- **Theorem 3.4** (`theorem: Ari implies every non trivial matrix`): for any non-trivial matrix
`M : ExtendedMatrix n m k` (`0 < n`), $\mathsf{Ari} \Rightarrow_{\mathrm{reg}} \mathsf{M}$. -/
theorem arithmetical_impliesReg_of_not_isTrivial {n m k : ℕ} (hn : 0 < n)
    (M : ExtendedMatrix n m k) (hnt : ¬ M.IsTrivial.{u}) :
    ExtendedMatrix.arithmetical.ImpliesReg.{u} M := by
  rcases le_or_gt n 2 with hle2 | hgt2
  · interval_cases n
    · rcases oneRow_isTrivial_or_isAntiTrivial.{u} M with hTriv | hAnti
      · exact False.elim (hnt hTriv)
      · exact fun C _ _ _ ↦ hAnti.holdsIn C
    · rcases M.twoRow_trichotomy.{u} with hTriv | hAnti | hEquiv
      · exact False.elim (hnt hTriv)
      · exact fun C _ _ _ ↦ hAnti.holdsIn C
      · intro C _ _ hAri
        have hMal : IsMaltsevCategory C := ((isArithmeticalCategory_iff C).mp hAri).1
        exact hEquiv.2 C ((isMaltsevCategory_iff C).mp hMal)
  · intro C _ _ hAri
    obtain ⟨hMal, hMaj⟩ := (isArithmeticalCategory_iff C).mp hAri
    have hPropMn : HasStrongMajorityProperty n C :=
      isMajorityCategory_implies_hasStrongMajorityProperty (by omega) C hMaj
    rw [M.holdsIn_iff]
    intro X R r _ S f hr
    let fac (p : Fin n × Fin n) := Regular.strongEpiMonoFactorisation (r ≫ piTwo X p.1 p.2)
    have hf_pair (p : Fin n × Fin n) :
        FactorsThrough (M.interpRightCol f ≫ piTwo X p.1 p.2) (fac p).m := by
      have htwo_nt : ¬ (M.twoRow p.1 p.2).IsTrivial.{u} :=
        ExtendedMatrix.not_isTrivial_twoRow hnt p.1 p.2
      have htwo_holds : (M.twoRow p.1 p.2).HoldsIn C := by
        rcases (M.twoRow p.1 p.2).twoRow_trichotomy.{u} with hTriv | hAnti | hEquiv
        · exact False.elim (htwo_nt hTriv)
        · exact hAnti.holdsIn C
        · exact hEquiv.2 C ((isMaltsevCategory_iff C).mp hMal)
      rw [ExtendedMatrix.holdsIn_iff] at htwo_holds
      let idx2 : Fin 2 → Fin n := fun t ↦ match t with | 0 => p.1 | 1 => p.2
      let Z : Fin 2 → C := fun t ↦ X (idx2 t)
      let isoProd : (∏ᶜ Z) ≅ X p.1 ⨯ X p.2 :=
        { hom := Limits.prod.lift (Pi.π Z 0) (Pi.π Z 1)
          inv := Pi.lift fun t : Fin 2 ↦
            match t with
            | 0 => Limits.prod.fst
            | 1 => Limits.prod.snd
          hom_inv_id := by apply Pi.hom_ext; intro t; fin_cases t <;> simp [Z, idx2]
          inv_hom_id := by ext <;> simp [Z, idx2] }
      have hinv : Mono isoProd.inv := ⟨fun {W} f₁ f₂ hEq ↦ by
        simpa [isoProd.inv_hom_id] using congrArg (· ≫ isoProd.hom) hEq⟩
      have hmZ : Mono ((fac p).m ≫ isoProd.inv) := mono_comp (fac p).m isoProd.inv
      let fTwo : ∀ t : Fin 2, Fin k → (S ⟶ Z t) := fun t v ↦ f (idx2 t) v
      have hleft : ∀ col : Fin m,
          FactorsThrough ((M.twoRow p.1 p.2).interpLeftCol fTwo col) ((fac p).m ≫ isoProd.inv) := by
        intro col
        obtain ⟨u, hu⟩ := (factorsThrough_iff _ _).mp (hr col)
        have hfacp : (fac p).e ≫ (fac p).m = r ≫ piTwo X p.1 p.2 := (fac p).fac
        refine ⟨u ≫ (fac p).e, ?_⟩
        rw [← Iso.cancel_iso_hom_right _ _ isoProd]
        ext
        · simp [isoProd, ExtendedMatrix.interpLeftCol_π, ExtendedMatrix.twoRow_left_zero,
            fTwo, idx2]
          simpa [ExtendedMatrix.interpLeftCol_π, Category.assoc] using
            congrArg (· ≫ Pi.π X p.1) hu
        · simp [isoProd, ExtendedMatrix.interpLeftCol_π, ExtendedMatrix.twoRow_left_one,
            fTwo, idx2]
          simpa [ExtendedMatrix.interpLeftCol_π, Category.assoc] using
            congrArg (· ≫ Pi.π X p.2) hu
      obtain ⟨g, hg⟩ :=
        (factorsThrough_iff _ _).mp (htwo_holds ((fac p).m ≫ isoProd.inv) fTwo hleft)
      refine ⟨g, ?_⟩
      have hg' := congrArg (· ≫ isoProd.hom) hg
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hg'
      rw [hg']
      ext
      · simp [isoProd, fTwo, idx2]
      · simp [isoProd, fTwo, idx2]
    choose gPair hgPair using hf_pair
    let Qp (p : Fin n × Fin n) := pullback (gPair p) (fac p).e
    let αp (p : Fin n × Fin n) : Qp p ⟶ S := pullback.fst (gPair p) (fac p).e
    let βp (p : Fin n × Fin n) : Qp p ⟶ R := pullback.snd (gPair p) (fac p).e
    have hαp_reg (p : Fin n × Fin n) : IsRegularEpi (αp p) := by
      have : IsRegularEpi (fac p).e := inferInstance
      exact inferInstance
    obtain ⟨Q, α, _, hα_strong, hα_fac⟩ :=
      Regular.exists_strongEpi_factorsThrough_finset
        (Finset.univ : Finset (Fin n × Fin n)) αp (fun p _ ↦ hαp_reg p)
    choose up hup using fun p : Fin n × Fin n ↦
      (factorsThrough_iff _ _).mp (hα_fac p (Finset.mem_univ p))
    have hα_proj : FactorsThrough (α ≫ M.interpRightCol f) r := by
      refine hPropMn r (α ≫ M.interpRightCol f) fun i j ↦ ?_
      let p : Fin n × Fin n := (i, j)
      have hfacp : (fac p).e ≫ (fac p).m = r ≫ piTwo X i j := (fac p).fac
      refine ⟨up p ≫ βp p, ?_⟩
      calc (up p ≫ βp p) ≫ r ≫ piTwo X i j
          = up p ≫ βp p ≫ r ≫ piTwo X i j := by simp only [Category.assoc]
        _ = up p ≫ βp p ≫ (fac p).e ≫ (fac p).m := by rw [hfacp]
        _ = up p ≫ (βp p ≫ (fac p).e) ≫ (fac p).m := by simp only [Category.assoc]
        _ = up p ≫ (αp p ≫ gPair p) ≫ (fac p).m := by rw [pullback.condition]
        _ = (up p ≫ αp p) ≫ gPair p ≫ (fac p).m := by simp only [Category.assoc]
        _ = (α ≫ M.interpRightCol f) ≫ piTwo X i j := by
            rw [hup p, hgPair p, Category.assoc]
    exact hα_proj.of_strongEpi_comp α

/-- **Theorem 3.4** (for bundled `RelMatrix`): for any non-trivial `M : RelMatrix`,
`RelMatrix.arithmetical.ImpliesReg.{u} M`. -/
theorem relMatrix_arithmetical_impliesReg_of_not_isTrivial (M : RelMatrix)
    (hnt : ¬ M.IsTrivial.{u}) :
    RelMatrix.arithmetical.ImpliesReg.{u} M :=
  arithmetical_impliesReg_of_not_isTrivial.{u} M.rows_pos M.matrix hnt

/-- **Theorem 3.4** (least non-trivial regular matrix class): for every non-trivial
`M : RelMatrix`, $\mathrm{mcreg}\{\mathsf{Ari}\} \subseteq \mathrm{mcreg}\{\mathsf{M}\}$. -/
theorem mcreg_arithmetical_least_nonTrivial (M : RelMatrix) (hnt : ¬ M.IsTrivial.{u}) :
    mcreg.{u} RelMatrix.arithmetical ⊆ mcreg.{u} M :=
  mcreg_subset_mcreg_iff.mpr (relMatrix_arithmetical_impliesReg_of_not_isTrivial.{u} M hnt)

/-! ### Corollary 3.5: Seven-way characterization of trivial matrices -/

/-- **Corollary 3.5**: for an extended matrix `M : ExtendedMatrix n m k` (`0 < n`), the following
seven statements are equivalent:
1. `M` is trivial (every finitely complete category with `M`-closed relations is thin);
2. Every pointed finitely complete category with `M`-closed relations is thin;
3. Every regular category with `M`-closed relations is thin;
4. Every finitary equational variety with `M`-closed relations satisfies $x = y$ in its theory;
5. $\mathsf{Set}^{\mathrm{op}}$ does not have `M`-closed relations;
6. $\mathsf{Set}_\ast^{\mathrm{op}}$ does not have `M`-closed relations;
7. $\mathsf{Bool}$ (`BoolAlg`) does not have `M`-closed relations. -/
theorem trivial_matrix_tfae {n m k : ℕ} (hn : 0 < n) (M : ExtendedMatrix n m k) :
    List.TFAE [
      M.IsTrivial.{u},
      ∀ (C : Type (u + 1)) [LargeCategory.{u} C] [HasFiniteLimits C] [Limits.HasZeroObject C],
        M.HoldsIn C → Quiver.IsThin C,
      ∀ (C : Type (u + 1)) [LargeCategory.{u} C] [Regular C],
        M.HoldsIn C → Quiver.IsThin C,
      ∀ {L : FirstOrder.Language.{0, 0}} [L.IsAlgebraic] (V : L.Variety),
        M.HoldsIn (FirstOrder.Language.Variety.ModelCat.{0, 0, u} V) →
          FirstOrder.Language.trivialFinEquation _ ∈
            FirstOrder.Language.finEquationalTheory
              (FirstOrder.Language.modelsFinEquations.{0, 0, u} V.equations),
      ¬ M.HoldsIn (Type u)ᵒᵖ,
      ¬ M.HoldsIn Pointed.{u}ᵒᵖ,
      ¬ M.HoldsIn BoolAlg.{u}
    ] := by
  tfae_have 1 → 2 := fun hTriv C _ _ _ hC ↦ hTriv.isThin C hC
  tfae_have 2 → 6 := fun hPt hHold ↦ not_isThin_pointedOp.{u} (hPt Pointed.{u}ᵒᵖ hHold)
  tfae_have 6 → 1 := fun hNotPt ↦
    M.isTrivial_iff_not_isBoolNonTrivial.{u}.mpr
      (mt M.holdsIn_pointedOp_iff_isBoolNonTrivial.{u}.mpr hNotPt)
  tfae_have 1 ↔ 5 :=
    M.isTrivial_iff_not_isBoolNonTrivial.{u}.trans
      (not_congr M.holdsIn_typeOp_iff_isBoolNonTrivial.{u}).symm
  tfae_have 1 → 3 := fun hTriv C _ _ hC ↦ hTriv.isThin C hC
  tfae_have 3 → 4 := fun hReg {L} _ V hV ↦ by
    have : Regular (Variety.ModelCat.{0, 0, u} V) :=
      Classical.choice (Variety.ModelCat.isBarrExact.{0, 0, u} V).1
    exact (Variety.isThin_modelCat_iff_trivialFinEquation_mem.{0, 0, u} V).mp
      (hReg (Variety.ModelCat.{0, 0, u} V) hV)
  tfae_have 4 → 7 := fun hVar hBool ↦ by
    have hRing : M.HoldsIn (Variety.ModelCat.{0, 0, u} booleanRingVariety) :=
      hBool.of_equivalence BoolAlg.equivBooleanRingVariety
    have hTrivEq := hVar booleanRingVariety hRing
    exact not_isThin_booleanRingVarietyModelCat.{u}
      ((Variety.isThin_modelCat_iff_trivialFinEquation_mem.{0, 0, u} booleanRingVariety).mpr
        hTrivEq)
  tfae_have 7 → 1 := fun hNotBool ↦ by
    by_contra hnt
    have hImp := arithmetical_impliesReg_of_not_isTrivial.{u} hn M hnt
    exact hNotBool (hImp BoolAlg.{u}
      ((isArithmeticalCategory_iff_holdsIn BoolAlg.{u}).mp BoolAlg.isArithmeticalCategory))
  tfae_finish

/-- **Corollary 3.5** (for bundled `RelMatrix`): the same seven-way equivalence for any
`M : RelMatrix`. -/
theorem relMatrix_trivial_tfae (M : RelMatrix) :
    List.TFAE [
      M.IsTrivial.{u},
      ∀ (C : Type (u + 1)) [LargeCategory.{u} C] [HasFiniteLimits C] [Limits.HasZeroObject C],
        M.HoldsIn C → Quiver.IsThin C,
      ∀ (C : Type (u + 1)) [LargeCategory.{u} C] [Regular C],
        M.HoldsIn C → Quiver.IsThin C,
      ∀ {L : FirstOrder.Language.{0, 0}} [L.IsAlgebraic] (V : L.Variety),
        M.HoldsIn (FirstOrder.Language.Variety.ModelCat.{0, 0, u} V) →
          FirstOrder.Language.trivialFinEquation _ ∈
            FirstOrder.Language.finEquationalTheory
              (FirstOrder.Language.modelsFinEquations.{0, 0, u} V.equations),
      ¬ M.HoldsIn (Type u)ᵒᵖ,
      ¬ M.HoldsIn Pointed.{u}ᵒᵖ,
      ¬ M.HoldsIn BoolAlg.{u}
    ] :=
  trivial_matrix_tfae.{u} M.rows_pos M.matrix

end Papers.arxiv_2401_06414
