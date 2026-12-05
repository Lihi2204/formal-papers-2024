module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soniya Takshak, Giorgos Kapetanakis,
   Rajendra Kumar Sharma, "$\mathbb{F}_q$-primitive points on varieties over finite fields",
   arXiv:2410.03836 (v1), https://arxiv.org/abs/2410.03836. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Norm.Defs

import Mathlib.RingTheory.Norm.Basic
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Field Norms on `AdjoinRoot` Quotients

Auxiliary lemmas for base change, splitting-field root-product expansion, multiplicativity in the
modulus, reciprocity, and linear specialization of `Algebra.norm F (AdjoinRoot.mk g f)` used in
`Papers.«arxiv-2410.03836».StepanovBound`:

- `Papers.«arxiv-2410.03836».nontrivial_adjoinRoot`
- `Papers.«arxiv-2410.03836».norm_adjoinRoot_one`
- `Papers.«arxiv-2410.03836».algebraMap_norm_adjoinRoot_mk`
- `Papers.«arxiv-2410.03836».algebraMap_norm_adjoinRoot_mk_eq_prod_roots`
- `Papers.«arxiv-2410.03836».norm_adjoinRoot_mk_mul_left`
- `Papers.«arxiv-2410.03836».norm_adjoinRoot_mk_comm`
- `Papers.«arxiv-2410.03836».norm_adjoinRoot_mk_X_sub_C`
-/

@[expose] public section

open Polynomial Finset
open scoped BigOperators

namespace Papers.arxiv_2410_03836

private lemma multiset_prod_map_const {α M : Type*} [CommMonoid M] (s : Multiset α) (c : M) :
    (s.map fun _ ↦ c).prod = c ^ s.card := by
  rw [Multiset.map_const', Multiset.prod_replicate]

private lemma multiset_prod_sub_swap {α R : Type*} [CommRing R] (s : Multiset α) (f : α → R)
    (y : R) :
    (s.map fun x ↦ f x - y).prod = (-1 : R) ^ s.card * (s.map fun x ↦ y - f x).prod := by
  rw [show (s.map fun x ↦ f x - y) = s.map fun x ↦ (-1 : R) * (y - f x) from
      Multiset.map_congr rfl fun _ _ ↦ by ring,
    Multiset.prod_map_mul, multiset_prod_map_const]

lemma nontrivial_adjoinRoot {F : Type*} [Field F] {g : F[X]} (hg : g.Monic)
    (hdeg : 0 < g.natDegree) : Nontrivial (AdjoinRoot g) := by
  let pb := AdjoinRoot.powerBasis hg.ne_zero
  have hdim : 0 < pb.dim := by rwa [AdjoinRoot.powerBasis_dim hg.ne_zero]
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  have h := congrArg (fun z ↦ pb.basis.repr z ⟨0, hdim⟩) h10
  have h1 : (1 : AdjoinRoot g) = pb.basis ⟨0, hdim⟩ := by rw [pb.basis_eq_pow]; simp
  rw [h1, pb.basis.repr_self, map_zero, Finsupp.single_eq_same, Finsupp.zero_apply] at h
  exact one_ne_zero h

private lemma subsingleton_adjoinRoot_one {F : Type*} [Field F] :
    Subsingleton (AdjoinRoot (1 : F[X])) := by
  refine subsingleton_of_zero_eq_one ?_
  have h0 : AdjoinRoot.mk (1 : F[X]) 1 = 0 := AdjoinRoot.mk_self; rw [map_one] at h0; exact h0.symm

lemma norm_adjoinRoot_one {F : Type*} [Field F] (x : AdjoinRoot (1 : F[X])) :
    Algebra.norm F x = 1 := by
  have _ : Subsingleton (AdjoinRoot (1 : F[X])) := subsingleton_adjoinRoot_one
  rw [Subsingleton.elim x 1, map_one]

lemma algebraMap_norm_adjoinRoot_mk {F E : Type*} [Field F] [Field E] [Algebra F E]
    {g : F[X]} (hg : g.Monic) (f : F[X]) :
    algebraMap F E (Algebra.norm F (AdjoinRoot.mk g f)) =
      Algebra.norm E (AdjoinRoot.mk (g.map (algebraMap F E)) (f.map (algebraMap F E))) := by
  rcases Nat.eq_zero_or_pos g.natDegree with hdeg0 | hdeg_pos
  · rw [eq_one_of_monic_natDegree_zero hg hdeg0, norm_adjoinRoot_one, map_one, Polynomial.map_one,
      norm_adjoinRoot_one]
  · set gE : E[X] := g.map (algebraMap F E); have hgE : gE.Monic := hg.map (algebraMap F E)
    have hdegE : gE.natDegree = g.natDegree := hg.natDegree_map (algebraMap F E)
    let pb := AdjoinRoot.powerBasis hg.ne_zero; let pbE := AdjoinRoot.powerBasis hgE.ne_zero
    have hdim : pb.dim = g.natDegree := AdjoinRoot.powerBasis_dim hg.ne_zero
    have hdimE : pbE.dim = gE.natDegree := AdjoinRoot.powerBasis_dim hgE.ne_zero
    let φ : AdjoinRoot g →+* AdjoinRoot gE :=
      AdjoinRoot.lift ((AdjoinRoot.of gE).comp (algebraMap F E))
        (AdjoinRoot.root gE) (by dsimp only [gE]; rw [← eval₂_map]; exact AdjoinRoot.eval₂_root _)
    have hφ_mk : ∀ p : F[X],
        φ (AdjoinRoot.mk g p) = AdjoinRoot.mk gE (p.map (algebraMap F E)) := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq => simp [map_add, ihp, ihq]
      | monomial n c =>
        simp only [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, AdjoinRoot.mk_C,
          AdjoinRoot.mk_X, φ, AdjoinRoot.lift_of, AdjoinRoot.lift_root, RingHom.coe_comp,
          Function.comp_apply]
    have hφ_basis : ∀ i : Fin pb.dim, φ (pb.basis i) = pbE.basis (Fin.cast (by omega) i) :=
      fun i ↦ by
        rw [pb.basis_eq_pow, pbE.basis_eq_pow]
        change φ (AdjoinRoot.root g ^ (i : ℕ)) = AdjoinRoot.root gE ^ (i : ℕ)
        rw [map_pow]; simp [φ]
    let eIdx : Fin pb.dim ≃ Fin pbE.dim := finCongr (by omega)
    have hsum_repr : ∀ (i : Fin pb.dim) (s : Finset (Fin pb.dim)) (c : Fin pb.dim → E),
        (∑ k ∈ s, pbE.basis.repr (c k • pbE.basis (eIdx k))) (eIdx i) =
          if i ∈ s then c i else 0 := fun i s c ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.add_apply, LinearEquiv.map_smul,
          pbE.basis.repr_self, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, ih]
        by_cases hia : i = a
        · subst hia; simp [ha]
        · simp [hia, Ne.symm hia]
    have hmat : ∀ i j : Fin pb.dim,
        algebraMap F E (Algebra.leftMulMatrix pb.basis (AdjoinRoot.mk g f) i j) =
          Algebra.leftMulMatrix pbE.basis (AdjoinRoot.mk gE (f.map (algebraMap F E)))
            (eIdx i) (eIdx j) := fun i j ↦ by
      have hφ_mul := congrArg φ (pb.basis.sum_repr (AdjoinRoot.mk g f * pb.basis j))
      rw [φ.map_mul, hφ_mk, hφ_basis, map_sum] at hφ_mul
      have hcoord := congrArg (fun z ↦ pbE.basis.repr z (eIdx i)) hφ_mul; rw [map_sum] at hcoord
      have hterm : ∀ k ∈ univ,
          pbE.basis.repr (φ ((pb.basis.repr (AdjoinRoot.mk g f * pb.basis j) k) • pb.basis k)) =
            pbE.basis.repr ((algebraMap F E
              (pb.basis.repr (AdjoinRoot.mk g f * pb.basis j) k)) • pbE.basis (eIdx k)) := by
        intro k _; congr 1; rw [Algebra.smul_def, Algebra.smul_def, map_mul, hφ_basis]
        change AdjoinRoot.lift _ _ _ (AdjoinRoot.of g _) * _ = _; rw [AdjoinRoot.lift_of]; rfl
      rw [Finset.sum_congr rfl hterm, hsum_repr i,
        ite_eq_left_iff.mpr fun h ↦ absurd (mem_univ i) h] at hcoord
      simp only [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]; exact hcoord
    rw [Algebra.norm_eq_matrix_det pb.basis, Algebra.norm_eq_matrix_det pbE.basis, RingHom.map_det,
      show (algebraMap F E).mapMatrix (Algebra.leftMulMatrix pb.basis (AdjoinRoot.mk g f)) =
        Matrix.reindex eIdx.symm eIdx.symm
          (Algebra.leftMulMatrix pbE.basis (AdjoinRoot.mk gE (f.map (algebraMap F E)))) from
        Matrix.ext fun i j ↦ by simp [hmat],
      Matrix.det_reindex_self]

private lemma splits_splittingField_of_dvd {F : Type*} [Field F] {P Q : F[X]}
    (hP : P ≠ 0) (hdvd : Q ∣ P) : (Q.map (algebraMap F (SplittingField P))).Splits :=
  (IsSplittingField.splits (SplittingField P) P).of_dvd (Polynomial.map_ne_zero hP)
    (Polynomial.map_dvd _ hdvd)

lemma algebraMap_norm_adjoinRoot_mk_eq_prod_roots
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    {g : F[X]} (hg : g.Monic) (hg_sp : (g.map (algebraMap F E)).Splits)
    (f : F[X]) (hf_sp : (f.map (algebraMap F E)).Splits) :
    algebraMap F E (Algebra.norm F (AdjoinRoot.mk g f)) =
      ((g.map (algebraMap F E)).roots.map (fun α ↦ (f.map (algebraMap F E)).eval α)).prod := by
  rcases Nat.eq_zero_or_pos g.natDegree with hdeg0 | hdeg_pos
  · rw [eq_one_of_monic_natDegree_zero hg hdeg0]; simp [norm_adjoinRoot_one]
  · rw [algebraMap_norm_adjoinRoot_mk hg f]
    set G : E[X] := g.map (algebraMap F E); set H : E[X] := f.map (algebraMap F E)
    have hG : G.Monic := hg.map (algebraMap F E)
    have hGdeg : G.natDegree = g.natDegree := hg.natDegree_map (algebraMap F E)
    let pbE := AdjoinRoot.powerBasis hG.ne_zero
    have _ : FiniteDimensional E (AdjoinRoot G) := pbE.finite
    have _ : Nontrivial (AdjoinRoot G) := nontrivial_adjoinRoot hG (by omega)
    have hfinE : Module.finrank E (AdjoinRoot G) = G.natDegree := by
      rw [pbE.finrank, AdjoinRoot.powerBasis_dim hG.ne_zero]
    have hG_roots_card : G.roots.card = G.natDegree := hg_sp.natDegree_eq_card_roots.symm
    rcases eq_or_ne H 0 with hH0 | hHne
    · rw [hH0, map_zero, Algebra.norm_zero]
      obtain ⟨α₀, hα₀⟩ := Multiset.exists_mem_of_ne_zero fun (h0 : G.roots = 0) ↦ by
        rw [h0, Multiset.card_zero] at hG_roots_card; omega
      exact (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨α₀, hα₀, eval_zero⟩)).symm
    · have hlin : ∀ β : E, Algebra.norm E (AdjoinRoot.mk G (X - C β)) =
          (-1 : E) ^ G.natDegree * G.eval β := fun β ↦ by
        rw [show AdjoinRoot.mk G (X - C β) = algebraMap E (AdjoinRoot G) (-1) *
              (AdjoinRoot.of G β - AdjoinRoot.root G) by
            rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_neg, map_one]; ring,
          map_mul, Algebra.norm_algebraMap, hfinE, AdjoinRoot.norm_algebraMap_sub_root hG β]
      have hG_eval : ∀ β : E, G.eval β = (G.roots.map fun α ↦ β - α).prod := fun β ↦ by
        conv_lhs => rw [hg_sp.eq_prod_roots_of_monic hG]; rw [eval_multiset_prod, Multiset.map_map]
        exact congrArg Multiset.prod (Multiset.map_congr rfl fun α _ ↦ by simp)
      have hH_eval : ∀ α : E, H.eval α =
          H.leadingCoeff * (H.roots.map fun β ↦ α - β).prod := fun α ↦ by
        conv_lhs => rw [hf_sp.eq_prod_roots]
        rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
        congr 1; exact congrArg Multiset.prod (Multiset.map_congr rfl fun β _ ↦ by simp)
      conv_lhs => rw [hf_sp.eq_prod_roots]; rw [map_mul, AdjoinRoot.mk_C, map_mul]
      change Algebra.norm E (algebraMap E (AdjoinRoot G) H.leadingCoeff) * _ = _
      rw [Algebra.norm_algebraMap, hfinE, map_multiset_prod, map_multiset_prod,
        Multiset.map_map, Multiset.map_map]; simp only [Function.comp_apply]
      rw [show (H.roots.map fun β ↦ Algebra.norm E (AdjoinRoot.mk G (X - C β))) =
          H.roots.map fun β ↦ (-1 : E) ^ G.natDegree * (G.roots.map fun α ↦ β - α).prod from
            Multiset.map_congr rfl fun β _ ↦ by rw [hlin β, hG_eval β],
        Multiset.prod_map_mul, multiset_prod_map_const, Multiset.prod_map_prod_map,
        show (G.roots.map fun α ↦ (H.roots.map fun β ↦ β - α).prod) =
          G.roots.map fun α ↦ (-1 : E) ^ H.roots.card * (H.roots.map fun β ↦ α - β).prod from
            Multiset.map_congr rfl fun α _ ↦ multiset_prod_sub_swap H.roots (fun β ↦ β) α,
        Multiset.prod_map_mul, multiset_prod_map_const, hG_roots_card, ← mul_assoc, ← mul_assoc,
        show H.leadingCoeff ^ G.natDegree * ((-1 : E) ^ G.natDegree) ^ H.roots.card *
            ((-1 : E) ^ H.roots.card) ^ G.natDegree = H.leadingCoeff ^ G.natDegree *
            (((-1 : E) ^ G.natDegree) ^ H.roots.card * ((-1 : E) ^ H.roots.card) ^ G.natDegree) by
          ring, ← pow_mul, ← pow_mul, mul_comm G.natDegree H.roots.card, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, mul_one, ← hG_roots_card, ← multiset_prod_map_const,
        ← Multiset.prod_map_mul]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun α _ ↦ (hH_eval α).symm)

lemma norm_adjoinRoot_mk_mul_left {F : Type*} [Field F]
    {g₁ g₂ : F[X]} (hg₁ : g₁.Monic) (hg₂ : g₂.Monic) (f : F[X]) :
    Algebra.norm F (AdjoinRoot.mk (g₁ * g₂) f) =
      Algebra.norm F (AdjoinRoot.mk g₁ f) * Algebra.norm F (AdjoinRoot.mk g₂ f) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · rcases Nat.eq_zero_or_pos g₁.natDegree with hd1 | hd1
    · rw [eq_one_of_monic_natDegree_zero hg₁ hd1, one_mul, norm_adjoinRoot_one, one_mul]
    · rcases Nat.eq_zero_or_pos g₂.natDegree with hd2 | hd2
      · rw [eq_one_of_monic_natDegree_zero hg₂ hd2, mul_one, norm_adjoinRoot_one, mul_one]
      · have _ : FiniteDimensional F (AdjoinRoot g₁) := (AdjoinRoot.powerBasis hg₁.ne_zero).finite
        have _ : FiniteDimensional F (AdjoinRoot (g₁ * g₂)) :=
          (AdjoinRoot.powerBasis (hg₁.mul hg₂).ne_zero).finite
        have _ : Nontrivial (AdjoinRoot g₁) := nontrivial_adjoinRoot hg₁ hd1
        have _ : Nontrivial (AdjoinRoot (g₁ * g₂)) :=
          nontrivial_adjoinRoot (hg₁.mul hg₂) (by rw [hg₁.natDegree_mul hg₂]; omega); simp
  · have hne : g₁ * g₂ * f ≠ 0 := mul_ne_zero (mul_ne_zero hg₁.ne_zero hg₂.ne_zero) hf0
    apply (algebraMap F (SplittingField (g₁ * g₂ * f))).injective
    rw [map_mul, algebraMap_norm_adjoinRoot_mk_eq_prod_roots (hg₁.mul hg₂)
        (splits_splittingField_of_dvd hne (dvd_mul_right _ _)) f
        (splits_splittingField_of_dvd hne (dvd_mul_left _ _)),
      algebraMap_norm_adjoinRoot_mk_eq_prod_roots hg₁
        (splits_splittingField_of_dvd hne (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) f
        (splits_splittingField_of_dvd hne (dvd_mul_left _ _)),
      algebraMap_norm_adjoinRoot_mk_eq_prod_roots hg₂
        (splits_splittingField_of_dvd hne (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)) f
        (splits_splittingField_of_dvd hne (dvd_mul_left _ _)),
      Polynomial.map_mul, Polynomial.roots_mul
        (mul_ne_zero (Polynomial.map_ne_zero hg₁.ne_zero) (Polynomial.map_ne_zero hg₂.ne_zero)),
      Multiset.map_add, Multiset.prod_add]

lemma norm_adjoinRoot_mk_comm {F : Type*} [Field F] {g P : F[X]} (hg : g.Monic) (hP : P.Monic) :
    Algebra.norm F (AdjoinRoot.mk g P) =
      (-1 : F) ^ (g.natDegree * P.natDegree) * Algebra.norm F (AdjoinRoot.mk P g) := by
  let E := SplittingField (g * P); have hne : g * P ≠ 0 := mul_ne_zero hg.ne_zero hP.ne_zero
  have hg_sp := splits_splittingField_of_dvd hne (dvd_mul_right g P)
  have hP_sp := splits_splittingField_of_dvd hne (dvd_mul_left P g)
  apply (algebraMap F E).injective; rw [map_mul, map_pow, map_neg, map_one,
    algebraMap_norm_adjoinRoot_mk_eq_prod_roots hg hg_sp P hP_sp,
    algebraMap_norm_adjoinRoot_mk_eq_prod_roots hP hP_sp g hg_sp]
  set G : E[X] := g.map (algebraMap F E); set Q : E[X] := P.map (algebraMap F E)
  have hev_prod : ∀ {A : E[X]}, A.Monic → A.Splits →
      ∀ α : E, A.eval α = (A.roots.map fun β ↦ α - β).prod := fun {A} hA hAsp α ↦ by
    conv_lhs => rw [hAsp.eq_prod_roots_of_monic hA]; rw [eval_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun β _ ↦ by simp)
  rw [show (G.roots.map fun α ↦ Q.eval α).prod =
        (G.roots.map fun α ↦ (Q.roots.map fun β ↦ α - β).prod).prod from
      congrArg Multiset.prod (Multiset.map_congr rfl fun α _ ↦ hev_prod (hP.map _) hP_sp α),
    show (Q.roots.map fun β ↦ G.eval β).prod =
      (Q.roots.map fun β ↦ (G.roots.map fun α ↦ β - α).prod).prod from
      congrArg Multiset.prod (Multiset.map_congr rfl fun β _ ↦ hev_prod (hg.map _) hg_sp β),
    Multiset.prod_map_prod_map, show (Q.roots.map fun β ↦ (G.roots.map fun α ↦ α - β).prod) =
      Q.roots.map fun β ↦ (-1 : E) ^ G.roots.card * (G.roots.map fun α ↦ β - α).prod from
      Multiset.map_congr rfl fun β _ ↦ multiset_prod_sub_swap G.roots (fun α ↦ α) β,
    Multiset.prod_map_mul, multiset_prod_map_const, ← hg_sp.natDegree_eq_card_roots,
    hg.natDegree_map, ← hP_sp.natDegree_eq_card_roots, hP.natDegree_map, ← pow_mul]

lemma norm_adjoinRoot_mk_X_sub_C {F : Type*} [Field F] (α : F) (f : F[X]) :
    Algebra.norm F (AdjoinRoot.mk (X - C α) f) = f.eval α := by
  rcases eq_or_ne f 0 with rfl | hf0
  · have _ : FiniteDimensional F (AdjoinRoot (X - C α)) :=
      (AdjoinRoot.powerBasis (monic_X_sub_C α).ne_zero).finite
    have _ : Nontrivial (AdjoinRoot (X - C α)) := nontrivial_adjoinRoot (monic_X_sub_C α) (by simp)
    simp
  · have hne : (X - C α) * f ≠ 0 := mul_ne_zero (monic_X_sub_C α).ne_zero hf0
    apply (algebraMap F (SplittingField ((X - C α) * f))).injective
    rw [algebraMap_norm_adjoinRoot_mk_eq_prod_roots (monic_X_sub_C α)
        (splits_splittingField_of_dvd hne (dvd_mul_right _ _)) f
        (splits_splittingField_of_dvd hne (dvd_mul_left _ _)),
      Polynomial.map_sub, map_X, map_C, roots_X_sub_C, Multiset.map_singleton,
      Multiset.prod_singleton, eval_map, eval₂_at_apply]

end Papers.arxiv_2410_03836
