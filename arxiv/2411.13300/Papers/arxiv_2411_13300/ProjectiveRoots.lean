module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Michel, Jasper Nalbach, Pierre
   Mathonet, Naïm Zénaïdi, Christopher W. Brown, Erika Ábrahám, James H. Davenport, Matthew
   England, "On Projective Delineability", arXiv:2411.13300 (v1),
   https://arxiv.org/abs/2411.13300v1, DOI: https://doi.org/10.1109/SYNASC65383.2024.00015.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13300.BinaryForms

import Mathlib.Algebra.Polynomial.Roots

/-!
# Projective Roots, Real Factorization, and Multiplicity Invariance

This module formalizes the first half of Section 3.3 of Michel et al., *On Projective
Delineability* (`arXiv:2411.13300v1`): projective roots of binary forms and bounded-degree
univariate polynomials, unique real factorization (`lemma:factorization`), and
$\mathrm{GL}(2, \mathbb{R})$-invariance of projective root multiplicities (`lemma:linkMult`).

## Main declarations

- `Papers.arxiv_2411_13300.IsProjRoot`, `Papers.arxiv_2411_13300.IsProjRootPoly`:
  projective roots in $\mathbb{RP}^1$ of binary forms and univariate polynomials.
- `Papers.arxiv_2411_13300.projRootMult`, `Papers.arxiv_2411_13300.projRootMultPoly`:
  projective root multiplicity in $\mathbb{RP}^1$.
- `Papers.arxiv_2411_13300.binaryForm_factorization`,
  `Papers.arxiv_2411_13300.binaryForm_factorization_unique`: real factorization of nonzero
  binary forms (`lemma:factorization`).
- `Papers.arxiv_2411_13300.projRootMult_rightComp`,
  `Papers.arxiv_2411_13300.projRootMultPoly_actPoly`: $\mathrm{GL}(2, \mathbb{R})$-invariance
  of projective root multiplicities (`lemma:linkMult`).
- `Papers.arxiv_2411_13300.exists_sl2_eval_first_col_ne_zero`: existence of a matrix
  $A \in \mathrm{SL}(2, \mathbb{R})$ avoiding the projective zero locus of a nonzero binary form.

## Source correspondence

- `preliminaries.tex`, Section `\label{sec:projroots}` (lines
  78–116): `IsProjRoot`, `IsProjRootPoly`, `projRootMult`, `projRootMultPoly`,
  `binaryForm_factorization`, `binaryForm_factorization_unique`, `projRootMult_rightComp`,
  `projRootMultPoly_actPoly`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial Projectivization
open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2411_13300

/-! ### Projective roots -/

/-- A point $p \in \mathbb{RP}^1$ is a projective root of a binary form $g \in \mathbb{R}[x, y]_d$
if $g$ vanishes on every (equivalently, any) nonzero representative of $p$. -/
def IsProjRoot (g : MvPolynomial (Fin 2) ℝ) (p : RP1) : Prop :=
  ∀ (v : Fin 2 → ℝ) (hv : v ≠ 0), Projectivization.mk ℝ v hv = p → MvPolynomial.eval v g = 0

/-- A point $p \in \mathbb{RP}^1$ is a projective root of $P \in \mathbb{R}[x]_{\le d}$ with
respect to degree $d$ if it is a projective root of $H^d(P)$. -/
def IsProjRootPoly (d : ℕ) (P : ℝ[X]) (p : RP1) : Prop :=
  IsProjRoot (homogenize d P) p

lemma isProjRootPoly_def (d : ℕ) (P : ℝ[X]) (p : RP1) :
    IsProjRootPoly d P p ↔ IsProjRoot (homogenize d P) p := Iff.rfl

lemma eval_smul_of_isHomogeneous {d : ℕ} {g : MvPolynomial (Fin 2) ℝ}
    (hg : g.IsHomogeneous d) (c : ℝ) (v : Fin 2 → ℝ) :
    MvPolynomial.eval (c • v) g = c ^ d * MvPolynomial.eval v g := by
  have hgsum : g = ∑ m ∈ g.support, MvPolynomial.monomial m (g.coeff m) := MvPolynomial.as_sum g
  conv_lhs => rw [hgsum]
  conv_rhs => rw [hgsum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hsum : m 0 + m 1 = d := by
    have h := hg (MvPolynomial.mem_support_iff.1 hm)
    rwa [fin2_weight_one] at h
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← hsum, pow_add]
  ring

lemma isProjRoot_mk_iff {d : ℕ} {g : MvPolynomial (Fin 2) ℝ} (hg : g.IsHomogeneous d)
    (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    IsProjRoot g (Projectivization.mk ℝ v hv) ↔ MvPolynomial.eval v g = 0 := by
  constructor
  · intro h
    exact h v hv rfl
  · intro hv0 w hw hmk
    rw [Projectivization.mk_eq_mk_iff'] at hmk
    obtain ⟨a, ha⟩ := hmk
    rw [← ha, eval_smul_of_isHomogeneous hg, hv0, mul_zero]

lemma isProjRoot_phi_iff {d : ℕ} {g : MvPolynomial (Fin 2) ℝ} (hg : g.IsHomogeneous d) (x : ℝ) :
    IsProjRoot g (phi x) ↔ (pullback g).IsRoot x := by
  rw [phi_def, isProjRoot_mk_iff hg, Polynomial.IsRoot, eval_pullback, iota_def]

lemma isProjRoot_infty_iff {d : ℕ} {g : MvPolynomial (Fin 2) ℝ} (hg : g.IsHomogeneous d) :
    IsProjRoot g infty ↔ (pullback g).coeff d = 0 := by
  rw [infty_def, isProjRoot_mk_iff hg]
  conv_lhs => rw [← homogenize_pullback hg]
  rw [eval_homogenize_at_x_zero, one_pow, mul_one]

lemma isProjRootPoly_phi_iff {d : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ d) (x : ℝ) :
    IsProjRootPoly d P (phi x) ↔ P.IsRoot x := by
  rw [IsProjRootPoly, isProjRoot_phi_iff (isHomogeneous_homogenize d P), pullback_homogenize hP]

lemma isProjRootPoly_infty_iff {d : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ d) :
    IsProjRootPoly d P infty ↔ P.coeff d = 0 := by
  rw [IsProjRootPoly, isProjRoot_infty_iff (isHomogeneous_homogenize d P), pullback_homogenize hP]

lemma isProjRoot_rightComp_iff {d : ℕ} {g : MvPolynomial (Fin 2) ℝ} (hg : g.IsHomogeneous d)
    (A : GL (Fin 2) ℝ) (p : RP1) :
    IsProjRoot (rightComp A.1 g) p ↔ IsProjRoot g (muA A p) := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [muA_mk, isProjRoot_mk_iff (isHomogeneous_rightComp A.1 hg), isProjRoot_mk_iff hg,
      eval_rightComp]

lemma isProjRootPoly_actPoly_iff {d : ℕ} (P : ℝ[X]) (A : GL (Fin 2) ℝ) (p : RP1) :
    IsProjRootPoly d (actPoly A.1 d P) p ↔ IsProjRootPoly d P (muA A p) := by
  rw [IsProjRootPoly, homogenize_actPoly,
    isProjRoot_rightComp_iff (isHomogeneous_homogenize d P), IsProjRootPoly]

lemma isProjRoot_mul_iff {d₁ d₂ : ℕ} {g₁ g₂ : MvPolynomial (Fin 2) ℝ}
    (hg₁ : g₁.IsHomogeneous d₁) (hg₂ : g₂.IsHomogeneous d₂) (p : RP1) :
    IsProjRoot (g₁ * g₂) p ↔ IsProjRoot g₁ p ∨ IsProjRoot g₂ p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [isProjRoot_mk_iff (hg₁.mul hg₂), isProjRoot_mk_iff hg₁, isProjRoot_mk_iff hg₂,
      map_mul, mul_eq_zero]

/-! ### Factorization helpers -/

private lemma prod_X_sub_C_pow_roots (s : Finset ℝ) (m : ℝ → ℕ) :
    (∏ r ∈ s, (Polynomial.X - Polynomial.C r) ^ m r).roots =
      ∑ r ∈ s, Multiset.replicate (m r) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hmul0 : (Polynomial.X - Polynomial.C a) ^ m a *
        ∏ r ∈ s, (Polynomial.X - Polynomial.C r) ^ m r ≠ 0 :=
      (((Polynomial.monic_X_sub_C a).pow _).mul
        (Polynomial.monic_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _)).ne_zero
    rw [Polynomial.roots_mul hmul0, ih, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Multiset.nsmul_singleton]

private lemma natDegree_prod_X_sub_C_pow (s : Finset ℝ) (m : ℝ → ℕ) :
    (∏ r ∈ s, (Polynomial.X - Polynomial.C r) ^ m r).natDegree = ∑ r ∈ s, m r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 : ((Polynomial.X - Polynomial.C a) ^ m a).Monic := (Polynomial.monic_X_sub_C a).pow _
    have h2 : (∏ r ∈ s, (Polynomial.X - Polynomial.C r) ^ m r).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _
    rw [Polynomial.natDegree_mul h1.ne_zero h2.ne_zero, ih, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, mul_one]

private lemma isHomogeneous_prod_linear (s : Finset ℝ) (m : ℝ → ℕ) :
    (∏ r ∈ s, (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C r * MvPolynomial.X 1) ^ m r)
      |>.IsHomogeneous (∑ r ∈ s, m r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_C (Fin 2) (1 : ℝ)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hlin : (MvPolynomial.X (0 : Fin 2) -
        MvPolynomial.C a * MvPolynomial.X (1 : Fin 2)).IsHomogeneous 1 := by
      have h1 := MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)
      have h2 := (MvPolynomial.isHomogeneous_C (Fin 2) a).mul
        (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2))
      simpa [sub_eq_add_neg] using h1.add (by simpa using h2.neg)
    simpa using (hlin.pow (m a)).mul ih

private lemma sum_rootMultiplicity_eq_card_roots (f : ℝ[X]) :
    ∑ r ∈ f.roots.toFinset, f.rootMultiplicity r = f.roots.card := by
  have hself := congrArg Multiset.card (Multiset.toFinset_sum_count_nsmul_eq f.roots)
  simpa [Polynomial.count_roots] using hself

private lemma exists_root_factorization_real (f : ℝ[X]) (hf : f ≠ 0) :
    ∃ R : ℝ[X], (∀ x : ℝ, ¬ R.IsRoot x) ∧
      f = (∏ r ∈ f.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ f.rootMultiplicity r) * R := by
  let P : ℝ[X] := ∏ r ∈ f.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ f.rootMultiplicity r
  have hP_eq : P = (f.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    have hself := (Multiset.toFinset_sum_count_nsmul_eq f.roots).symm
    have hmap : f.roots.map (fun r ↦ Polynomial.X - Polynomial.C r) =
        ∑ r ∈ f.roots.toFinset,
          Multiset.replicate (f.roots.count r) (Polynomial.X - Polynomial.C r) := by
      conv_lhs => rw [hself]
      have hsum : ∀ s : Finset ℝ,
          (∑ r ∈ s, f.roots.count r • ({r} : Multiset ℝ)).map
            (fun r ↦ Polynomial.X - Polynomial.C r) =
          ∑ r ∈ s, Multiset.replicate (f.roots.count r) (Polynomial.X - Polynomial.C r) := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih,
            Multiset.nsmul_singleton, Multiset.map_replicate]
      exact hsum f.roots.toFinset
    rw [hmap, Multiset.prod_sum]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Multiset.prod_replicate, Polynomial.count_roots]
  have hdvd : P ∣ f := by
    rw [hP_eq]
    exact Polynomial.prod_multiset_X_sub_C_dvd f
  obtain ⟨R, hR⟩ := hdvd
  have hR0 : R ≠ 0 := fun h ↦ hf (by rw [hR, h, mul_zero])
  refine ⟨R, fun x hx ↦ ?_, hR⟩
  have hP0 : P ≠ 0 := fun h0 ↦ hf (by rw [hR, h0, zero_mul])
  have hmult_f : f.rootMultiplicity x = P.rootMultiplicity x + R.rootMultiplicity x := by
    rw [hR, Polynomial.rootMultiplicity_mul (mul_ne_zero hP0 hR0)]
  have hmult_P : P.rootMultiplicity x = f.rootMultiplicity x := by
    rw [hP_eq]
    have hroots := Polynomial.roots_multiset_prod_X_sub_C f.roots
    rw [← Polynomial.count_roots, ← Polynomial.count_roots, hroots]
  have hR_pos : 0 < R.rootMultiplicity x := (Polynomial.rootMultiplicity_pos hR0).2 hx
  omega

/-- Lemma `lemma:factorization`: every nonzero binary form $g \in \mathbb{R}[x, y]_d$ factors
as $y^{d - \deg(\iota^{*d} g)} \prod_i (x - x_i y)^{m_i} Q(x, y)$ where $x_i$ are the distinct
real roots of $\iota^{*d} g$ with multiplicities $m_i$ and $Q$ is a binary form without
projective roots. -/
theorem binaryForm_factorization {d : ℕ} {g : MvPolynomial (Fin 2) ℝ}
    (hg : g.IsHomogeneous d) (hg0 : g ≠ 0) :
    ∃ Q : MvPolynomial (Fin 2) ℝ,
      Q.IsHomogeneous ((pullback g).natDegree - (pullback g).roots.card) ∧
      (∀ p : RP1, ¬ IsProjRoot Q p) ∧
      g = (MvPolynomial.X 1) ^ (d - (pullback g).natDegree) *
        (∏ r ∈ (pullback g).roots.toFinset,
          (MvPolynomial.X 0 - MvPolynomial.C r * MvPolynomial.X 1) ^
            (pullback g).rootMultiplicity r) * Q := by
  set f := pullback g
  have hf0 : f ≠ 0 := fun h0 ↦
    hg0 (by rw [← homogenize_pullback hg, show pullback g = 0 from h0, homogenize_zero])
  have hf_deg : f.natDegree ≤ d := natDegree_pullback_le hg
  obtain ⟨R, hR_noroot, hf_eq⟩ := exists_root_factorization_real f hf0
  let P : ℝ[X] := ∏ r ∈ f.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ f.rootMultiplicity r
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _
  have hP0 : P ≠ 0 := hP_monic.ne_zero
  have hR0 : R ≠ 0 := fun h ↦ hf0 (by rw [hf_eq, h, mul_zero])
  have hP_deg : P.natDegree = f.roots.card := by
    rw [natDegree_prod_X_sub_C_pow, sum_rootMultiplicity_eq_card_roots]
  have hf_sum_deg : f.natDegree = f.roots.card + R.natDegree := by
    conv_lhs => rw [hf_eq]
    rw [Polynomial.natDegree_mul hP0 hR0, hP_deg]
  have hR_deg : R.natDegree = f.natDegree - f.roots.card := by omega
  let Q : MvPolynomial (Fin 2) ℝ := homogenize R.natDegree R
  have hQ_hom : Q.IsHomogeneous (f.natDegree - f.roots.card) := by
    change (homogenize R.natDegree R).IsHomogeneous (f.natDegree - f.roots.card)
    rw [← hR_deg]
    exact isHomogeneous_homogenize R.natDegree R
  have hQ_noroot : ∀ p : RP1, ¬ IsProjRoot Q p := by
    intro p hp
    by_cases hinf : p = infty
    · subst hinf
      rw [isProjRoot_infty_iff (isHomogeneous_homogenize R.natDegree R),
        pullback_homogenize le_rfl] at hp
      exact Polynomial.leadingCoeff_ne_zero.2 hR0 hp
    · have hp_eq : p = phi (phiInv ⟨p, hinf⟩) := (phi_phiInv ⟨p, hinf⟩).symm
      rw [hp_eq, isProjRoot_phi_iff (isHomogeneous_homogenize R.natDegree R),
        pullback_homogenize le_rfl] at hp
      exact hR_noroot (phiInv ⟨p, hinf⟩) hp
  have hhom_P : homogenize P.natDegree P =
      ∏ r ∈ f.roots.toFinset,
        (MvPolynomial.X 0 - MvPolynomial.C r * MvPolynomial.X 1) ^ f.rootMultiplicity r := by
    have hdeg_s : ∀ s : Finset ℝ,
        homogenize (∑ r ∈ s, f.rootMultiplicity r)
          (∏ r ∈ s, (Polynomial.X - Polynomial.C r) ^ f.rootMultiplicity r) =
        ∏ r ∈ s, (MvPolynomial.X 0 - MvPolynomial.C r * MvPolynomial.X 1) ^
          f.rootMultiplicity r := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp [homogenize_def]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
        have h1 : ((Polynomial.X - Polynomial.C a) ^ f.rootMultiplicity a).natDegree ≤
            f.rootMultiplicity a := by simp
        have h2 : (∏ r ∈ s, (Polynomial.X - Polynomial.C r) ^ f.rootMultiplicity r).natDegree ≤
            ∑ r ∈ s, f.rootMultiplicity r := by
          rw [natDegree_prod_X_sub_C_pow]
        have hpow_a :
            homogenize (f.rootMultiplicity a)
              ((Polynomial.X - Polynomial.C a) ^ f.rootMultiplicity a) =
            (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C a * MvPolynomial.X 1) ^
              f.rootMultiplicity a := by
          have hp := homogenize_pow (d := 1) (k := f.rootMultiplicity a)
            (P := Polynomial.X - Polynomial.C a) (by simp)
          simpa [homogenize_X_sub_C] using hp
        rw [homogenize_mul h1 h2, ih, hpow_a]
    rw [hP_deg, ← sum_rootMultiplicity_eq_card_roots]
    exact hdeg_s f.roots.toFinset
  have hhom_1 : homogenize (d - f.natDegree) (1 : ℝ[X]) =
      MvPolynomial.X (1 : Fin 2) ^ (d - f.natDegree) := by
    rw [homogenize_def, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      simp [Polynomial.coeff_one, hk0]
    · intro h0
      exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0
  refine ⟨Q, hQ_hom, hQ_noroot, ?_⟩
  have hmul : homogenize d f =
      homogenize (d - f.natDegree) (1 : ℝ[X]) *
        (homogenize P.natDegree P * homogenize R.natDegree R) := by
    have h1 : d = (d - f.natDegree) + (P.natDegree + R.natDegree) := by omega
    have h2 : homogenize ((d - f.natDegree) + (P.natDegree + R.natDegree)) (1 * (P * R)) =
        homogenize (d - f.natDegree) (1 : ℝ[X]) *
          (homogenize P.natDegree P * homogenize R.natDegree R) := by
      rw [homogenize_mul (by simp) Polynomial.natDegree_mul_le, homogenize_mul le_rfl le_rfl]
    rw [← h1, one_mul, ← hf_eq] at h2
    exact h2
  rw [← homogenize_pullback hg, show pullback g = f from rfl, hmul, hhom_1, hhom_P, mul_assoc]

/-- Uniqueness part of Lemma `lemma:factorization`: the multiplicity at $\infty$, the finite set
of distinct real roots with their multiplicities, and the root-free homogeneous factor $Q$ are all
uniquely determined by $g$. -/
theorem binaryForm_factorization_unique {d m₀ q : ℕ} {g Q : MvPolynomial (Fin 2) ℝ}
    (hg : g.IsHomogeneous d) (hg0 : g ≠ 0) (s : Finset ℝ) (m : ℝ → ℕ)
    (hm : ∀ r ∈ s, 0 < m r) (hQ_hom : Q.IsHomogeneous q) (hQ_noroot : ∀ p : RP1, ¬ IsProjRoot Q p)
    (hfac : g = (MvPolynomial.X 1) ^ m₀ *
      (∏ r ∈ s, (MvPolynomial.X 0 - MvPolynomial.C r * MvPolynomial.X 1) ^ m r) * Q) :
    m₀ = d - (pullback g).natDegree ∧
      s = (pullback g).roots.toFinset ∧
      (∀ r ∈ s, m r = (pullback g).rootMultiplicity r) ∧
      q = (pullback g).natDegree - (pullback g).roots.card ∧
      (∏ r ∈ s, (Polynomial.X - Polynomial.C r) ^ m r) * pullback Q = pullback g := by
  set f := pullback g
  have hf0 : f ≠ 0 := fun h0 ↦
    hg0 (by rw [← homogenize_pullback hg, show pullback g = 0 from h0, homogenize_zero])
  have hQ0 : Q ≠ 0 := fun h0 ↦ hg0 (by rw [hfac, h0, mul_zero])
  have hf_eq : f = (∏ r ∈ s, (Polynomial.X - Polynomial.C r) ^ m r) * pullback Q := by
    have h := congrArg pullback hfac
    simpa [f, map_mul, map_pow, map_prod] using h
  have hP_monic : (∏ r ∈ s, (Polynomial.X - Polynomial.C r) ^ m r).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _
  have hQ_pb_noroot : ∀ x : ℝ, ¬ (pullback Q).IsRoot x := fun x hx ↦
    hQ_noroot (phi x) ((isProjRoot_phi_iff hQ_hom x).2 hx)
  have hQ_pb_deg : (pullback Q).natDegree = q := by
    refine le_antisymm (natDegree_pullback_le hQ_hom) (Polynomial.le_natDegree_of_ne_zero ?_)
    intro hcoeff
    exact hQ_noroot infty ((isProjRoot_infty_iff hQ_hom).2 hcoeff)
  have hQ_pb0 : pullback Q ≠ 0 := fun h0 ↦
    hQ0 (by rw [← homogenize_pullback hQ_hom, h0, homogenize_zero])
  have hP_roots : (∏ r ∈ s, (Polynomial.X - Polynomial.C r) ^ m r).roots =
      ∑ r ∈ s, Multiset.replicate (m r) r := prod_X_sub_C_pow_roots s m
  have hf_roots : f.roots = ∑ r ∈ s, Multiset.replicate (m r) r := by
    rw [hf_eq, Polynomial.roots_mul (mul_ne_zero hP_monic.ne_zero hQ_pb0), hP_roots]
    have hQr : (pullback Q).roots = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      exact hQ_pb_noroot x ((Polynomial.mem_roots hQ_pb0).1 hx)
    rw [hQr, add_zero]
  have hcount : ∀ x : ℝ, f.rootMultiplicity x = if x ∈ s then m x else 0 := by
    intro x
    rw [← Polynomial.count_roots, hf_roots, Multiset.count_sum']
    by_cases hx : x ∈ s
    · rw [ite_eq_left hx, Finset.sum_eq_single x]
      · simp
      · intro r _ hrx
        simp [Multiset.count_replicate, hrx]
      · exact fun h ↦ absurd hx h
    · rw [ite_eq_right hx]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrx : r ≠ x := fun h ↦ hx (h ▸ hr)
      simp [Multiset.count_replicate, hrx]
  have hs_eq : s = f.roots.toFinset := by
    ext x
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0, ← Polynomial.rootMultiplicity_pos hf0,
      hcount x]
    by_cases hx : x ∈ s
    · simp [hx, hm x hx]
    · simp [hx]
  have hm_eq : ∀ r ∈ s, m r = f.rootMultiplicity r := fun r hr ↦ by
    rw [hcount r, ite_eq_left hr]
  have hsum_m : ∑ r ∈ s, m r = f.roots.card := by
    rw [hf_roots]
    simp
  have hP_deg : (∏ r ∈ s, (Polynomial.X - Polynomial.C r) ^ m r).natDegree = f.roots.card := by
    rw [natDegree_prod_X_sub_C_pow, hsum_m]
  have hf_deg : f.natDegree = f.roots.card + q := by
    conv_lhs => rw [hf_eq]
    rw [Polynomial.natDegree_mul hP_monic.ne_zero hQ_pb0, hP_deg, hQ_pb_deg]
  have hd_eq : m₀ + f.roots.card + q = d := by
    have hdeg_fac : g.IsHomogeneous (m₀ + f.roots.card + q) := by
      rw [hfac]
      have hy : (MvPolynomial.X (1 : Fin 2) ^ m₀ : MvPolynomial (Fin 2) ℝ).IsHomogeneous m₀ := by
        simpa using (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2)).pow m₀
      have hprod := isHomogeneous_prod_linear s m
      rw [hsum_m] at hprod
      exact (hy.mul hprod).mul hQ_hom
    obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.2 hg0
    have h1 := hg (MvPolynomial.mem_support_iff.1 hμ)
    have h2 := hdeg_fac (MvPolynomial.mem_support_iff.1 hμ)
    omega
  exact ⟨by omega, hs_eq, hm_eq, by omega, hf_eq.symm⟩

/-! ### Projective root multiplicities and `lemma:linkMult` -/

/-- The multiplicity of $p \in \mathbb{RP}^1$ as a projective root of a binary form
$g \in \mathbb{R}[x, y]_d$ (`preliminaries.tex`, Section 3.3). Returns $0$ if $g = 0$. -/
noncomputable def projRootMult (d : ℕ) (g : MvPolynomial (Fin 2) ℝ) (p : RP1) : ℕ := by
  classical
  exact if g = 0 then 0
    else if hp : p = infty then d - (pullback g).natDegree
    else (pullback g).rootMultiplicity (phiInv ⟨p, hp⟩)

/-- The multiplicity of $p \in \mathbb{RP}^1$ as a projective root of $P \in \mathbb{R}[x]_{\le d}$
with respect to degree $d$. -/
noncomputable def projRootMultPoly (d : ℕ) (P : ℝ[X]) (p : RP1) : ℕ :=
  projRootMult d (homogenize d P) p

lemma projRootMultPoly_def (d : ℕ) (P : ℝ[X]) (p : RP1) :
    projRootMultPoly d P p = projRootMult d (homogenize d P) p := rfl

@[simp]
lemma projRootMult_zero (d : ℕ) (p : RP1) : projRootMult d 0 p = 0 := by
  simp [projRootMult]

lemma projRootMult_infty {d : ℕ} {g : MvPolynomial (Fin 2) ℝ} (hg0 : g ≠ 0) :
    projRootMult d g infty = d - (pullback g).natDegree := by
  simp [projRootMult, hg0]

lemma projRootMult_phi {d : ℕ} {g : MvPolynomial (Fin 2) ℝ} (hg0 : g ≠ 0) (x : ℝ) :
    projRootMult d g (phi x) = (pullback g).rootMultiplicity x := by
  unfold projRootMult
  rw [ite_eq_right hg0, dite_eq_right (phi_ne_infty x), phiInv_phi]

lemma projRootMultPoly_infty {d : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ d) (hP0 : P ≠ 0) :
    projRootMultPoly d P infty = d - P.natDegree := by
  have hhom0 : homogenize d P ≠ 0 := fun h ↦ hP0 (by rw [← pullback_homogenize hP, h, map_zero])
  rw [projRootMultPoly, projRootMult_infty hhom0, pullback_homogenize hP]

lemma projRootMultPoly_phi {d : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ d) (hP0 : P ≠ 0) (x : ℝ) :
    projRootMultPoly d P (phi x) = P.rootMultiplicity x := by
  have hhom0 : homogenize d P ≠ 0 := fun h ↦ hP0 (by rw [← pullback_homogenize hP, h, map_zero])
  rw [projRootMultPoly, projRootMult_phi hhom0, pullback_homogenize hP]

lemma projRootMult_pos_iff_isProjRoot {d : ℕ} {g : MvPolynomial (Fin 2) ℝ}
    (hg : g.IsHomogeneous d) (hg0 : g ≠ 0) (p : RP1) :
    0 < projRootMult d g p ↔ IsProjRoot g p := by
  have hf0 : pullback g ≠ 0 := fun h ↦
    hg0 (by rw [← homogenize_pullback hg, h, homogenize_zero])
  have hf_deg : (pullback g).natDegree ≤ d := natDegree_pullback_le hg
  by_cases hp : p = infty
  · subst hp
    rw [projRootMult_infty hg0, isProjRoot_infty_iff hg]
    constructor
    · intro hpos
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · intro hcoeff
      have hlt : (pullback g).natDegree < d := by
        refine lt_of_le_of_ne hf_deg fun heq ↦ ?_
        rw [← heq] at hcoeff
        exact Polynomial.leadingCoeff_ne_zero.2 hf0 hcoeff
      omega
  · have hp_eq : p = phi (phiInv ⟨p, hp⟩) := (phi_phiInv ⟨p, hp⟩).symm
    rw [hp_eq, projRootMult_phi hg0, isProjRoot_phi_iff hg, Polynomial.rootMultiplicity_pos hf0]

lemma projRootMultPoly_pos_iff {d : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ d) (hP0 : P ≠ 0)
    (p : RP1) :
    0 < projRootMultPoly d P p ↔ IsProjRootPoly d P p := by
  have hhom0 : homogenize d P ≠ 0 := fun h ↦ hP0 (by rw [← pullback_homogenize hP, h, map_zero])
  exact projRootMult_pos_iff_isProjRoot (isHomogeneous_homogenize d P) hhom0 p

lemma projRootMult_mul {d₁ d₂ : ℕ} {g₁ g₂ : MvPolynomial (Fin 2) ℝ}
    (hg₁ : g₁.IsHomogeneous d₁) (hg₂ : g₂.IsHomogeneous d₂) (hg₁0 : g₁ ≠ 0) (hg₂0 : g₂ ≠ 0)
    (p : RP1) :
    projRootMult (d₁ + d₂) (g₁ * g₂) p = projRootMult d₁ g₁ p + projRootMult d₂ g₂ p := by
  have hf₁0 : pullback g₁ ≠ 0 := fun h ↦
    hg₁0 (by rw [← homogenize_pullback hg₁, h, homogenize_zero])
  have hf₂0 : pullback g₂ ≠ 0 := fun h ↦
    hg₂0 (by rw [← homogenize_pullback hg₂, h, homogenize_zero])
  have h12 : g₁ * g₂ ≠ 0 := mul_ne_zero hg₁0 hg₂0
  by_cases hp : p = infty
  · subst hp
    rw [projRootMult_infty h12, projRootMult_infty hg₁0, projRootMult_infty hg₂0,
      map_mul, Polynomial.natDegree_mul hf₁0 hf₂0]
    have hle₁ := natDegree_pullback_le hg₁
    have hle₂ := natDegree_pullback_le hg₂
    omega
  · have hp_eq : p = phi (phiInv ⟨p, hp⟩) := (phi_phiInv ⟨p, hp⟩).symm
    rw [hp_eq, projRootMult_phi h12, projRootMult_phi hg₁0, projRootMult_phi hg₂0,
      map_mul, Polynomial.rootMultiplicity_mul (mul_ne_zero hf₁0 hf₂0)]

lemma projRootMult_pow {d k : ℕ} {g : MvPolynomial (Fin 2) ℝ}
    (hg : g.IsHomogeneous d) (hg0 : g ≠ 0) (p : RP1) :
    projRootMult (k * d) (g ^ k) p = k * projRootMult d g p := by
  induction k with
  | zero =>
    simp only [zero_mul, pow_zero]
    by_cases hp : p = infty
    · subst hp
      simp [projRootMult]
    · have hp_eq : p = phi (phiInv ⟨p, hp⟩) := (phi_phiInv ⟨p, hp⟩).symm
      rw [hp_eq, projRootMult_phi one_ne_zero, map_one, ← Polynomial.C_1,
        Polynomial.rootMultiplicity_C]
  | succ n ih =>
    have hgn : (g ^ n).IsHomogeneous (n * d) := by
      simpa [mul_comm] using hg.pow n
    rw [Nat.succ_mul, pow_succ, projRootMult_mul hgn hg (pow_ne_zero n hg0) hg0,
      ih, Nat.succ_mul]

private lemma projRootMult_eq_one_of_linear {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (p : RP1) :
    projRootMult 1 (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1) p =
      let _ := Classical.propDecidable
      if IsProjRoot (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1) p
      then 1 else 0 := by
  classical
  set L : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1
  have hL_hom : L.IsHomogeneous 1 := by
    have h1 := (MvPolynomial.isHomogeneous_C (Fin 2) a).mul
      (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2))
    have h2 := (MvPolynomial.isHomogeneous_C (Fin 2) b).mul
      (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2))
    simpa [L] using h1.add h2
  have hL0 : L ≠ 0 := by
    intro h0
    rcases hab with ha | hb
    · have h1 := congrArg (MvPolynomial.eval ![1, 0]) h0
      exact ha (by simpa [L] using h1)
    · have h1 := congrArg (MvPolynomial.eval ![0, 1]) h0
      exact hb (by simpa [L] using h1)
  have hpb : pullback L = Polynomial.C a * Polynomial.X + Polynomial.C b := by
    simp [L]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := hab.resolve_left (not_not.2 ha)
    have hpb' : pullback L = Polynomial.C b := by simp [hpb, ha]
    by_cases hp : p = infty
    · subst hp
      rw [projRootMult_infty hL0, hpb', Polynomial.natDegree_C]
      have hroot : IsProjRoot L infty := by
        rw [isProjRoot_infty_iff hL_hom, hpb']
        simp
      rw [ite_eq_left hroot]
    · have hp_eq : p = phi (phiInv ⟨p, hp⟩) := (phi_phiInv ⟨p, hp⟩).symm
      rw [hp_eq, projRootMult_phi hL0, hpb', Polynomial.rootMultiplicity_C]
      have hnoroot : ¬ IsProjRoot L (phi (phiInv ⟨p, hp⟩)) := by
        rw [isProjRoot_phi_iff hL_hom, hpb', Polynomial.IsRoot, Polynomial.eval_C]
        exact hb
      rw [ite_eq_right hnoroot]
  · have hdeg : (pullback L).natDegree = 1 := by
      rw [hpb, Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;>
        simp [Polynomial.natDegree_C_mul ha]
    by_cases hp : p = infty
    · subst hp
      rw [projRootMult_infty hL0, hdeg, Nat.sub_self]
      have hnoroot : ¬ IsProjRoot L infty := by
        rw [isProjRoot_infty_iff hL_hom, hpb]
        simpa using ha
      rw [ite_eq_right hnoroot]
    · have hp_eq : p = phi (phiInv ⟨p, hp⟩) := (phi_phiInv ⟨p, hp⟩).symm
      set x := phiInv ⟨p, hp⟩
      rw [hp_eq, projRootMult_phi hL0, isProjRoot_phi_iff hL_hom]
      have hfac : pullback L = Polynomial.C a * (Polynomial.X - Polynomial.C (-b / a)) := by
        rw [hpb, mul_sub, ← map_mul]
        have : a * (-b / a) = -b := by field_simp [ha]
        rw [this, map_neg, sub_neg_eq_add]
      rw [hfac, Polynomial.rootMultiplicity_mul
        (mul_ne_zero (Polynomial.C_ne_zero.2 ha) (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.rootMultiplicity_C, zero_add, Polynomial.rootMultiplicity_X_sub_C]
      by_cases hx : x = -b / a
      · have hroot : (Polynomial.C a * (Polynomial.X - Polynomial.C (-b / a))).IsRoot x := by
          simp [Polynomial.IsRoot, hx]
        rw [ite_eq_left hx, ite_eq_left hroot]
      · have hnoroot : ¬ (Polynomial.C a * (Polynomial.X - Polynomial.C (-b / a))).IsRoot x := by
          simp [Polynomial.IsRoot, ha, sub_eq_zero, hx]
        rw [ite_eq_right hx, ite_eq_right hnoroot]

private lemma projRootMult_rightComp_linear {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (A : GL (Fin 2) ℝ) (p : RP1) :
    projRootMult 1 (rightComp A.1
        (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1)) p =
      projRootMult 1
        (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1) (muA A p) := by
  classical
  set L : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1
  have hL_hom : L.IsHomogeneous 1 := by
    have h1 := (MvPolynomial.isHomogeneous_C (Fin 2) a).mul
      (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2))
    have h2 := (MvPolynomial.isHomogeneous_C (Fin 2) b).mul
      (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2))
    simpa [L] using h1.add h2
  set a' := a * A.1 0 0 + b * A.1 1 0
  set b' := a * A.1 0 1 + b * A.1 1 1
  have hRL : rightComp A.1 L =
      MvPolynomial.C a' * MvPolynomial.X 0 + MvPolynomial.C b' * MvPolynomial.X 1 := by
    simp only [L, a', b', map_add, map_mul, rightComp_C, rightComp_X_zero, rightComp_X_one]
    ring
  have hab' : a' ≠ 0 ∨ b' ≠ 0 := by
    by_contra h0
    push Not at h0
    have hL0 : rightComp A.1 L = 0 := by rw [hRL, h0.1, h0.2]; simp
    have hL0' : L = 0 := by
      have := congrArg (rightComp A⁻¹.1) hL0
      rw [← rightComp_mul, map_zero] at this
      simpa [rightComp_one] using this
    rcases hab with ha | hb
    · have h1 := congrArg (MvPolynomial.eval ![1, 0]) hL0'
      exact ha (by simpa [L] using h1)
    · have h1 := congrArg (MvPolynomial.eval ![0, 1]) hL0'
      exact hb (by simpa [L] using h1)
  rw [hRL, projRootMult_eq_one_of_linear hab', ← hRL,
    projRootMult_eq_one_of_linear hab, isProjRoot_rightComp_iff hL_hom]

private lemma rightComp_ne_zero_of_gl (A : GL (Fin 2) ℝ) {g : MvPolynomial (Fin 2) ℝ}
    (hg0 : g ≠ 0) : rightComp A.1 g ≠ 0 := by
  intro h0
  have := congrArg (rightComp A⁻¹.1) h0
  rw [← rightComp_mul, map_zero] at this
  exact hg0 (by simpa [rightComp_one] using this)

/-- Lemma `lemma:linkMult` (for binary forms): for $g \in \mathbb{R}[x, y]_d$ and
$A \in \mathrm{GL}(2, \mathbb{R})$, the projective root multiplicity of $p$ in $R_A g$ equals
the projective root multiplicity of $\mu_A(p)$ in $g$. -/
theorem projRootMult_rightComp {d : ℕ} {g : MvPolynomial (Fin 2) ℝ}
    (hg : g.IsHomogeneous d) (A : GL (Fin 2) ℝ) (p : RP1) :
    projRootMult d (rightComp A.1 g) p = projRootMult d g (muA A p) := by
  by_cases hg0 : g = 0
  · subst hg0
    simp
  obtain ⟨Q, hQ_hom, hQ_noroot, hfac⟩ := binaryForm_factorization hg hg0
  set f := pullback g
  set m₀ := d - f.natDegree
  set s := f.roots.toFinset
  set q := f.natDegree - f.roots.card
  have hQ0 : Q ≠ 0 := fun h ↦ hg0 (by rw [hfac, h, mul_zero])
  have hRQ0 : rightComp A.1 Q ≠ 0 := rightComp_ne_zero_of_gl A hQ0
  have hQ_mult : projRootMult q Q (muA A p) = 0 := by
    by_contra hpos
    exact hQ_noroot (muA A p)
      ((projRootMult_pos_iff_isProjRoot hQ_hom hQ0 (muA A p)).1 (Nat.pos_of_ne_zero hpos))
  have hRQ_mult : projRootMult q (rightComp A.1 Q) p = 0 := by
    by_contra hpos
    have hroot := (projRootMult_pos_iff_isProjRoot (isHomogeneous_rightComp A.1 hQ_hom) hRQ0 p).1
      (Nat.pos_of_ne_zero hpos)
    exact hQ_noroot (muA A p) ((isProjRoot_rightComp_iff hQ_hom A p).1 hroot)
  have hcard : ∑ r ∈ s, f.rootMultiplicity r = f.roots.card := sum_rootMultiplicity_eq_card_roots f
  have hdeg_f : f.natDegree ≤ d := natDegree_pullback_le hg
  have hcard_le : f.roots.card ≤ f.natDegree := Polynomial.card_roots' f
  have hd_eq : m₀ + (∑ r ∈ s, f.rootMultiplicity r) + q = d := by omega
  have hprod_ne : ∀ t : Finset ℝ,
      (∏ r ∈ t, (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C r * MvPolynomial.X 1) ^
        f.rootMultiplicity r) ≠ 0 := fun t ↦
    Finset.prod_ne_zero_iff.2 fun r _ ↦ pow_ne_zero _ fun h0 ↦ by
      have := congrArg (MvPolynomial.eval ![1, 0]) h0
      simp at this
  have hprod_eq : ∀ t : Finset ℝ,
      projRootMult (∑ r ∈ t, f.rootMultiplicity r)
        (rightComp A.1 (∏ r ∈ t,
          (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C r * MvPolynomial.X 1) ^
            f.rootMultiplicity r)) p =
      projRootMult (∑ r ∈ t, f.rootMultiplicity r)
        (∏ r ∈ t, (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C r * MvPolynomial.X 1) ^
          f.rootMultiplicity r) (muA A p) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.prod_empty, map_one]
      have h1 : ∀ q : RP1, projRootMult 0 (1 : MvPolynomial (Fin 2) ℝ) q = 0 := fun q ↦ by
        simpa using projRootMult_pow (d := 1) (k := 0) (MvPolynomial.isHomogeneous_X ℝ 0)
          (MvPolynomial.X_ne_zero 0) q
      rw [h1 p, h1 (muA A p)]
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, map_mul]
      set L := MvPolynomial.X (0 : Fin 2) - MvPolynomial.C a * MvPolynomial.X (1 : Fin 2)
      have hL_eq : L = MvPolynomial.C 1 * MvPolynomial.X 0 +
          MvPolynomial.C (-a) * MvPolynomial.X 1 := by
        simp [L, sub_eq_add_neg]
      have hL_hom : L.IsHomogeneous 1 := by
        have h1 := MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)
        have h2 := (MvPolynomial.isHomogeneous_C (Fin 2) a).mul
          (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2))
        simpa [L, sub_eq_add_neg] using h1.add (by simpa using h2.neg)
      have hL0 : L ≠ 0 := fun h0 ↦ by
        have := congrArg (MvPolynomial.eval ![1, 0]) h0
        simp [L] at this
      have hRL0 : rightComp A.1 L ≠ 0 := rightComp_ne_zero_of_gl A hL0
      have hRt0 : rightComp A.1 (∏ r ∈ t,
          (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C r * MvPolynomial.X 1) ^
            f.rootMultiplicity r) ≠ 0 := rightComp_ne_zero_of_gl A (hprod_ne t)
      have hPow_hom : (L ^ f.rootMultiplicity a).IsHomogeneous (f.rootMultiplicity a) := by
        simpa using hL_hom.pow (f.rootMultiplicity a)
      rw [projRootMult_mul (isHomogeneous_rightComp A.1 hPow_hom)
        (isHomogeneous_rightComp A.1 (isHomogeneous_prod_linear t f.rootMultiplicity))
        (rightComp_ne_zero_of_gl A (pow_ne_zero _ hL0)) hRt0,
        projRootMult_mul hPow_hom (isHomogeneous_prod_linear t f.rootMultiplicity)
        (pow_ne_zero _ hL0) (hprod_ne t), ih, map_pow]
      congr 1
      have hpow1 := projRootMult_pow (d := 1) (k := f.rootMultiplicity a)
        (isHomogeneous_rightComp A.1 hL_hom) hRL0 p
      have hpow2 := projRootMult_pow (d := 1) (k := f.rootMultiplicity a) hL_hom hL0 (muA A p)
      rw [mul_one] at hpow1 hpow2
      rw [hpow1, hpow2, hL_eq, projRootMult_rightComp_linear (Or.inl one_ne_zero)]
  have hy_hom : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℝ 1
  have hy0 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) ≠ 0 := MvPolynomial.X_ne_zero 1
  have hRy0 : rightComp A.1 (MvPolynomial.X (1 : Fin 2)) ≠ 0 := rightComp_ne_zero_of_gl A hy0
  have hy_eq : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.C 0 * MvPolynomial.X 0 + MvPolynomial.C 1 * MvPolynomial.X 1 := by
    simp
  set ym₀ : MvPolynomial (Fin 2) ℝ := MvPolynomial.X (1 : Fin 2) ^ m₀
  set prodS : MvPolynomial (Fin 2) ℝ :=
    ∏ r ∈ s, (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C r * MvPolynomial.X 1) ^
      f.rootMultiplicity r
  have hym₀_hom : ym₀.IsHomogeneous m₀ := by simpa [ym₀] using hy_hom.pow m₀
  have hprodS_hom : prodS.IsHomogeneous (∑ r ∈ s, f.rootMultiplicity r) :=
    isHomogeneous_prod_linear s f.rootMultiplicity
  have hym₀0 : ym₀ ≠ 0 := pow_ne_zero _ hy0
  have hprodS0 : prodS ≠ 0 := hprod_ne s
  conv_lhs => rw [← hd_eq, hfac]
  conv_rhs => rw [← hd_eq, hfac]
  rw [map_mul, projRootMult_mul (isHomogeneous_rightComp A.1 (hym₀_hom.mul hprodS_hom))
      (isHomogeneous_rightComp A.1 hQ_hom)
      (rightComp_ne_zero_of_gl A (mul_ne_zero hym₀0 hprodS0)) hRQ0,
    projRootMult_mul (hym₀_hom.mul hprodS_hom) hQ_hom (mul_ne_zero hym₀0 hprodS0) hQ0,
    hRQ_mult, hQ_mult, add_zero, add_zero, map_mul,
    projRootMult_mul (isHomogeneous_rightComp A.1 hym₀_hom)
      (isHomogeneous_rightComp A.1 hprodS_hom)
      (rightComp_ne_zero_of_gl A hym₀0) (rightComp_ne_zero_of_gl A hprodS0),
    projRootMult_mul hym₀_hom hprodS_hom hym₀0 hprodS0, hprod_eq s]
  congr 1
  simp only [ym₀, map_pow]
  have hpow1 := projRootMult_pow (d := 1) (k := m₀) (isHomogeneous_rightComp A.1 hy_hom) hRy0 p
  have hpow2 := projRootMult_pow (d := 1) (k := m₀) hy_hom hy0 (muA A p)
  rw [mul_one] at hpow1 hpow2
  rw [hpow1, hpow2, hy_eq, projRootMult_rightComp_linear (Or.inr one_ne_zero)]

/-- Lemma `lemma:linkMult` (for univariate polynomials): for $P \in \mathbb{R}[x]_{\le d}$ and
$A \in \mathrm{GL}(2, \mathbb{R})$, the projective root multiplicity of $p$ in $A^{*d} P$ equals
the projective root multiplicity of $\mu_A(p)$ in $P$. -/
theorem projRootMultPoly_actPoly {d : ℕ} (P : ℝ[X]) (A : GL (Fin 2) ℝ) (p : RP1) :
    projRootMultPoly d (actPoly A.1 d P) p = projRootMultPoly d P (muA A p) := by
  rw [projRootMultPoly, homogenize_actPoly, projRootMult_rightComp (isHomogeneous_homogenize d P),
    projRootMultPoly]

/-- A nonzero binary form over $\mathbb{R}$ does not vanish identically on $\mathbb{R}^2_*$:
there exists $(a, b) \neq (0, 0)$ with $g(a, b) \neq 0$. -/
lemma exists_eval_ne_zero_of_isHomogeneous {d : ℕ} {g : MvPolynomial (Fin 2) ℝ}
    (hg : g.IsHomogeneous d) (hg0 : g ≠ 0) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ MvPolynomial.eval v g ≠ 0 := by
  have hf0 : pullback g ≠ 0 := fun h ↦
    hg0 (by rw [← homogenize_pullback hg, h, homogenize_zero])
  obtain ⟨x, -, hx⟩ :=
    Set.Infinite.exists_notMem_finset Set.infinite_univ (pullback g).roots.toFinset
  refine ⟨![x, 1], iota_ne_zero x, ?_⟩
  rw [← eval_pullback]
  intro hroot
  exact hx (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hf0).2 hroot))

/-- For any nonzero binary form $g \in \mathbb{R}[x, y]_d$, there exists
$A \in \mathrm{GL}(2, \mathbb{R})$ with $\det(A) = 1$ such that $g(a_{11}, a_{21}) \neq 0$. -/
lemma exists_sl2_eval_first_col_ne_zero {d : ℕ} {g : MvPolynomial (Fin 2) ℝ}
    (hg : g.IsHomogeneous d) (hg0 : g ≠ 0) :
    ∃ A : GL (Fin 2) ℝ, A.1.det = 1 ∧ MvPolynomial.eval ![A.1 0 0, A.1 1 0] g ≠ 0 := by
  obtain ⟨v, hv, hgv⟩ := exists_eval_ne_zero_of_isHomogeneous hg hg0
  have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  let r := v 0 ^ 2 + v 1 ^ 2
  have hr : r ≠ 0 := hpos.ne'
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![v 0, -v 1 / r; v 1, v 0 / r]
  have hdet : M.det = 1 := by
    simp only [M, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hr]
    ring
  let A : GL (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [hdet]; exact one_ne_zero)
  refine ⟨A, hdet, ?_⟩
  have hcol : ![A.1 0 0, A.1 1 0] = v := by
    ext i
    fin_cases i <;> simp [A, M]
  rwa [hcol]

end Papers.arxiv_2411_13300
