module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Saaltink, "Mutually orthogoval
   projective and affine spaces", arXiv:2403.12860 (v1), https://arxiv.org/abs/2403.12860. Original
   paper copyright (c) 2024 Mark Saaltink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2403_12860.KroneckerField
public import Papers.arxiv_2403_12860.ProjectiveSymmetry

import PaperLib.LinearAlgebra.Projectivization.Subspace
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

/-!
# Odd-Dimensional Orthogoval Projective Spaces and Erratum 3

Section 3 (Part B) odd-dimensional constructions ($\mathrm{PG}(3, \mathbb{F}_2)$ and
$\mathrm{PG}(3, \mathbb{F}_3)$) and Erratum 3 counterexamples for Mark Saaltink,
*Mutually orthogoval projective and affine spaces* (`arXiv:2403.12860v1`), formalized under
standard Lean axioms.

## Main declarations

- Lemma (lines 398–405, $\mathrm{PG}(3, \mathbb{F}_2)$): `sigma15`, `sigma15_pow_seven`,
  `exists_seven_isMutuallyOrthogoval_pg_three_f2_of_card`,
  `exists_seven_isMutuallyOrthogoval_pg_three_f2_on`,
  `exists_seven_isMutuallyOrthogoval_pg_three_galoisField`.
- Erratum 3 (line 402): `X_pow_five_add_X_add_one_factor`,
  `not_irreducible_X_pow_five_add_X_add_one`,
  `pow_three_eq_one_of_pow_five_add_self_add_one_eq_zero`,
  `not_injective_zpow_of_pow_five_add_self_add_one_eq_zero`,
  `not_injective_mk_zpow_of_pow_five_add_self_add_one_eq_zero`,
  `not_isOrthomorphism_sigma15_of_rev_poly_of_root`,
  `not_isOrthomorphism_sigma15_of_rev_poly`.
- `\label{thm:lo-pg3-f3}` (lines 407–416, $\mathrm{PG}(3, \mathbb{F}_3)$): `sigma40`,
  `exists_pair_isOrthogoval_pg_three_f3_of_card`,
  `exists_finset_pair_isMutuallyOrthogoval_pg_three_f3_of_card`,
  `exists_pair_isOrthogoval_pg_three_f3_on`,
  `exists_pair_isOrthogoval_pg_three_galoisField`.

## Source correspondence

- `higher-dimensions.tex`, Section 3:
  - Lines 398–405: `sigma15`, `exists_seven_isMutuallyOrthogoval_pg_three_f2_of_card`.
  - Lines 407–416 (`\label{thm:lo-pg3-f3}`): `sigma40`,
    `exists_pair_isOrthogoval_pg_three_f3_of_card`.

## Formalization notes

- At line 402 of `higher-dimensions.tex`, the source prints $z \in \mathbb{F}_{16}$ satisfying
  $z^5 + z + 1$. Over $\mathbb{F}_2$, $X^5 + X + 1 = (X^2 + X + 1)(X^3 + X^2 + 1)$ is reducible,
  and any root $z \in \mathbb{F}_{16}$ satisfies $z^3 = 1$, so $i \mapsto z^i$ is not injective
  on $\{0,\dots,14\}$. Moreover, the primitive degree-4 polynomial $z^4 + z^3 + 1 = 0$ fails the
  stated permutation `(0,4,5,6,2,10,7)(1,11,8,12,14,9,13)` at $\{10,13,14\} \mapsto \{7,1,9\}$
  (`not_isOrthomorphism_sigma15_of_rev_poly`). The unique primitive degree-4 polynomial realizing
  the stated cycle is $z^4 + z + 1 = 0$.
-/

public section

namespace Papers.arxiv_2403_12860

open scoped LinearAlgebra.Projectivization Polynomial

/-! ### 1. Linear Independence via 3×3 Determinants and Packed Power Checks -/

private def checkPowsSeq (p base d R N k : ℕ) (f : ℕ → ℕ) : Bool :=
  (f 0 == 1) &&
    allPow2 (N - 1) (fun j =>
      f (j + 1) == mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) (f j) base)
      k 0

private lemma checkPowsSeq_spec {p base d R N k : ℕ} [Fact p.Prime] (hpb : p ≤ base)
    (hd2 : 2 ≤ d) (hR : isNormPacked p base d R = true) (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base)
    (hpow : N - 1 ≤ 2 ^ k) (hN : 1 ≤ N) {f : ℕ → ℕ}
    (hchk : checkPowsSeq p base d R N k f = true) :
    ∀ j < N, isNormPacked p base d (f j) = true ∧
      Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
          (polyOfPacked p base d (f j)) =
        (AdjoinRoot.root (kroneckerModPoly p base d R)) ^ j := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hb1 : 1 < base := lt_of_lt_of_le hp1 hpb
  have hd1 : 1 ≤ d := by omega
  rw [checkPowsSeq, Bool.and_eq_true, beq_iff_eq] at hchk
  have hstep := allPow2_iff_forall hpow hchk.2
  intro j hj
  induction j with
  | zero =>
    rw [hchk.1]
    exact ⟨isNormPacked_one hp1 hb1 hd1, by rw [polyOfPacked_one hb1 hd1, map_one, pow_zero]⟩
  | succ j ih =>
    have hjN : j < N := by omega
    obtain ⟨hnorm_j, hev_j⟩ := ih hjN
    have hf_eq : f (j + 1) =
        mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) (f j) base := by
      simpa using hstep j (by omega)
    have hm := mulPackedFast_spec hp1 hpb hd1 hR hbound_mul hbound_red hnorm_j
      (isNormPacked_base hp1 hpb hd2)
    have ha := adjoinRoot_aeval_polyOfPacked_eq (p := p) (base := base) (d := d) (R := R)
      (polyOfPacked p base d (f j) * polyOfPacked p base d base)
      (polyOfPacked p base d
        (mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) (f j) base))
      (by rw [kroneckerModPoly_def]; exact hm.2)
    rw [hf_eq]
    refine ⟨hm.1, ?_⟩
    rw [← ha, map_mul, hev_j, polyOfPacked_base hb1 hd2, Polynomial.aeval_X, pow_succ]

private lemma permCongr_pow_eq {α β : Type*} (e : α ≃ β) (p : Equiv.Perm α) (k : ℕ) :
    e.permCongr p ^ k = e.permCongr (p ^ k) := by
  induction k with
  | zero => ext y; simp
  | succ k ih => rw [pow_succ, pow_succ, ih]; ext y; simp [Equiv.Perm.mul_apply]

private lemma permCongr_one_eq {α β : Type*} (e : α ≃ β) :
    e.permCongr (1 : Equiv.Perm α) = 1 := by
  ext y; simp

private lemma pow_eq_pow_of_lt_orderOf {G : Type*} [Group G] (u : G) {a b : ℕ}
    (ha : a < orderOf u) (hb : b < orderOf u) (h : u ^ a = u ^ b) : a = b :=
  pow_injOn_Iio_orderOf ha hb h

private def det3Int (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℤ) : ℤ :=
  a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)

private def hasNonzeroDet3Aux (p base x0 x1 x2 r0 r1 r2 : ℕ) : Bool :=
  let d := det3Int
    (limb base r0 x0 : ℤ) (limb base r0 x1 : ℤ) (limb base r0 x2 : ℤ)
    (limb base r1 x0 : ℤ) (limb base r1 x1 : ℤ) (limb base r1 x2 : ℤ)
    (limb base r2 x0 : ℤ) (limb base r2 x1 : ℤ) (limb base r2 x2 : ℤ)
  d % (p : ℤ) != 0

private def hasNonzeroDet3 (p base x0 x1 x2 : ℕ) : Bool :=
  hasNonzeroDet3Aux p base x0 x1 x2 0 1 2 ||
  hasNonzeroDet3Aux p base x0 x1 x2 0 1 3 ||
  hasNonzeroDet3Aux p base x0 x1 x2 0 2 3 ||
  hasNonzeroDet3Aux p base x0 x1 x2 1 2 3

private lemma linearIndependent_of_det3Int_ne_zero {p : ℕ} [Fact p.Prime]
    (M : Fin 4 → Fin 3 → ZMod p) {r0 r1 r2 : Fin 4}
    (hdet : M r0 0 * (M r1 1 * M r2 2 - M r1 2 * M r2 1) -
            M r0 1 * (M r1 0 * M r2 2 - M r1 2 * M r2 0) +
            M r0 2 * (M r1 0 * M r2 1 - M r1 1 * M r2 0) ≠ 0)
    {g : Fin 3 → ZMod p} (hg : ∀ j : Fin 4, g 0 * M j 0 + g 1 * M j 1 + g 2 * M j 2 = 0) :
    g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 := by
  let D := M r0 0 * (M r1 1 * M r2 2 - M r1 2 * M r2 1) -
           M r0 1 * (M r1 0 * M r2 2 - M r1 2 * M r2 0) +
           M r0 2 * (M r1 0 * M r2 1 - M r1 1 * M r2 0)
  have e0 := hg r0; have e1 := hg r1; have e2 := hg r2
  have hg0 : D * g 0 = 0 := by
    dsimp [D]
    linear_combination (M r1 1 * M r2 2 - M r1 2 * M r2 1) * e0 -
      (M r0 1 * M r2 2 - M r0 2 * M r2 1) * e1 +
      (M r0 1 * M r1 2 - M r0 2 * M r1 1) * e2
  have hg1 : D * g 1 = 0 := by
    dsimp [D]
    linear_combination -(M r1 0 * M r2 2 - M r1 2 * M r2 0) * e0 +
      (M r0 0 * M r2 2 - M r0 2 * M r2 0) * e1 -
      (M r0 0 * M r1 2 - M r0 2 * M r1 0) * e2
  have hg2 : D * g 2 = 0 := by
    dsimp [D]
    linear_combination (M r1 0 * M r2 1 - M r1 1 * M r2 0) * e0 -
      (M r0 0 * M r2 1 - M r0 1 * M r2 0) * e1 +
      (M r0 0 * M r1 1 - M r0 1 * M r1 0) * e2
  exact ⟨(mul_eq_zero.mp hg0).resolve_left hdet,
    (mul_eq_zero.mp hg1).resolve_left hdet,
    (mul_eq_zero.mp hg2).resolve_left hdet⟩

private lemma linearIndependent_of_hasNonzeroDet3 {p base R : ℕ} [Fact p.Prime]
    (hirr : Irreducible (kroneckerModPoly p base 4 R)) {x0 x1 x2 : ℕ}
    (hdet : hasNonzeroDet3 p base x0 x1 x2 = true) :
    LinearIndependent (ZMod p)
      ![Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base 4 R))
          (polyOfPacked p base 4 x0),
        Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base 4 R))
          (polyOfPacked p base 4 x1),
        Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base 4 R))
          (polyOfPacked p base 4 x2)] := by
  have _ : Fact (Irreducible (kroneckerModPoly p base 4 R)) := ⟨hirr⟩
  let L := AdjoinRoot (kroneckerModPoly p base 4 R)
  let α : L := AdjoinRoot.root (kroneckerModPoly p base 4 R)
  let pk : Fin 3 → ℕ := ![x0, x1, x2]
  let M : Fin 4 → Fin 3 → ZMod p := fun j c ↦ ((limb base j.1 (pk c) : ℕ) : ZMod p)
  have hli_pow : LinearIndependent (ZMod p) (fun j : Fin 4 ↦ α ^ j.1) := by
    let pb := AdjoinRoot.powerBasis (kroneckerModPoly_monic (p := p) (base := base)
      (d := 4) (R := R)).ne_zero
    have hdeg : (kroneckerModPoly p base 4 R).natDegree = 4 := kroneckerModPoly_natDegree (by omega)
    have hdim : pb.dim = 4 := by rw [AdjoinRoot.powerBasis_dim, hdeg]
    have hli := pb.basis.linearIndependent.comp (finCongr hdim.symm)
      (finCongr hdim.symm).injective
    convert hli using 1
    ext j
    change α ^ j.1 = pb.basis ((finCongr hdim.symm) j)
    rw [pb.basis_eq_pow, AdjoinRoot.powerBasis_gen]; rfl
  have hae (c : Fin 3) : Polynomial.aeval α (polyOfPacked p base 4 (pk c)) =
      ∑ j : Fin 4, M j c • α ^ j.1 := by
    rw [polyOfPacked_eq_sum, map_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [M, Algebra.smul_def]
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  have hsum_exp : g 0 • Polynomial.aeval α (polyOfPacked p base 4 x0) +
      g 1 • Polynomial.aeval α (polyOfPacked p base 4 x1) +
      g 2 • Polynomial.aeval α (polyOfPacked p base 4 x2) = 0 := by
    rw [Fin.sum_univ_three] at hsum; exact hsum
  have hsum' : ∑ j : Fin 4, (g 0 * M j 0 + g 1 * M j 1 + g 2 * M j 2) • α ^ j.1 = 0 := by
    calc ∑ j : Fin 4, (g 0 * M j 0 + g 1 * M j 1 + g 2 * M j 2) • α ^ j.1
        = ∑ j : Fin 4, (∑ c : Fin 3, g c * M j c) • α ^ j.1 := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [Fin.sum_univ_three]
      _ = ∑ c : Fin 3, g c • ∑ j : Fin 4, M j c • α ^ j.1 := by
          simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
          exact Finset.sum_comm
      _ = ∑ c : Fin 3, g c • Polynomial.aeval α (polyOfPacked p base 4 (pk c)) := by
          refine Finset.sum_congr rfl fun c _ ↦ by rw [hae c]
      _ = g 0 • Polynomial.aeval α (polyOfPacked p base 4 x0) +
            g 1 • Polynomial.aeval α (polyOfPacked p base 4 x1) +
            g 2 • Polynomial.aeval α (polyOfPacked p base 4 x2) := by
          rw [Fin.sum_univ_three]; rfl
      _ = 0 := hsum_exp
  have hg_row : ∀ j : Fin 4, g 0 * M j 0 + g 1 * M j 1 + g 2 * M j 2 = 0 := fun j ↦
    (Fintype.linearIndependent_iff.mp hli_pow)
      (fun j : Fin 4 ↦ g 0 * M j 0 + g 1 * M j 1 + g 2 * M j 2) hsum' j
  have haux (r0 r1 r2 : Fin 4) (h : hasNonzeroDet3Aux p base x0 x1 x2 r0.1 r1.1 r2.1 = true) :
      g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 := by
    simp only [hasNonzeroDet3Aux, bne_iff_ne, ne_eq] at h
    have hz : ((det3Int (limb base r0.1 x0 : ℤ) (limb base r0.1 x1 : ℤ) (limb base r0.1 x2 : ℤ)
        (limb base r1.1 x0 : ℤ) (limb base r1.1 x1 : ℤ) (limb base r1.1 x2 : ℤ)
        (limb base r2.1 x0 : ℤ) (limb base r2.1 x1 : ℤ) (limb base r2.1 x2 : ℤ) : ℤ) : ZMod p) ≠
        0 := by
      intro h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      exact h (Int.emod_eq_zero_of_dvd h0)
    have hdetM : M r0 0 * (M r1 1 * M r2 2 - M r1 2 * M r2 1) -
        M r0 1 * (M r1 0 * M r2 2 - M r1 2 * M r2 0) +
        M r0 2 * (M r1 0 * M r2 1 - M r1 1 * M r2 0) ≠ 0 := by
      convert hz using 1
      simp only [det3Int, M, pk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
    exact linearIndependent_of_det3Int_ne_zero M hdetM hg_row
  have hgoal : g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 := by
    simp only [hasNonzeroDet3, Bool.or_eq_true] at hdet
    rcases hdet with ((h | h) | h) | h
    · exact haux 0 1 2 h
    · exact haux 0 1 3 h
    · exact haux 0 2 3 h
    · exact haux 1 2 3 h
  intro c; fin_cases c <;> tauto

private lemma linearIndependent_three_of_not_collinear_on_pg {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (eV : (Fin 4 → K) ≃ₗ[K] V)
    {v₀ v₁ v₂ : V} (h0 : v₀ ≠ 0) (h1 : v₁ ≠ 0) (h2 : v₂ ≠ 0)
    (hli : LinearIndependent K ![v₀, v₁, v₂]) :
    ¬ ∃ l ∈ (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K V))).lines,
      Projectivization.mk K v₀ h0 ∈ l ∧ Projectivization.mk K v₁ h1 ∈ l ∧
        Projectivization.mk K v₂ h2 ∈ l := by
  rintro ⟨l, hl, hp0, hp1, hp2⟩
  rw [ProjectiveSpaceOn.lines_eq_flatsOfRank_two,
    ProjectiveSpaceOn.mem_flatsOfRank_ofLinearEquiv_iff] at hl
  obtain ⟨W, hWdim, rfl⟩ := hl
  simp only [Equiv.coe_refl, Set.image_id] at hp0 hp1 hp2
  have hmem0 : v₀ ∈ W.submodule := (W.mem_submodule_iff h0).mpr hp0
  have hmem1 : v₁ ∈ W.submodule := (W.mem_submodule_iff h1).mpr hp1
  have hmem2 : v₂ ∈ W.submodule := (W.mem_submodule_iff h2).mpr hp2
  have _ : FiniteDimensional K W.submodule := Module.finite_of_finrank_eq_succ hWdim
  let f : Fin 3 → W.submodule := fun i ↦
    match i with
    | 0 => ⟨v₀, hmem0⟩
    | 1 => ⟨v₁, hmem1⟩
    | 2 => ⟨v₂, hmem2⟩
  have hlif : LinearIndependent K f := by
    have hcomp : W.submodule.subtype ∘ f = ![v₀, v₁, v₂] := by
      ext i; fin_cases i <;> rfl
    exact LinearIndependent.of_comp W.submodule.subtype (hcomp ▸ hli)
  have hle := hlif.fintype_card_le_finrank
  rw [Fintype.card_fin, hWdim] at hle
  omega

private lemma not_linearIndependent_of_mem_line {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (eV : (Fin 4 → K) ≃ₗ[K] V)
    {l : Set (ℙ K V)} (hl : l ∈ (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K V))).lines)
    {v₀ v₁ v₂ : V} (h0 : v₀ ≠ 0) (h1 : v₁ ≠ 0) (h2 : v₂ ≠ 0)
    (hp0 : Projectivization.mk K v₀ h0 ∈ l) (hp1 : Projectivization.mk K v₁ h1 ∈ l)
    (hp2 : Projectivization.mk K v₂ h2 ∈ l) :
    ¬ LinearIndependent K ![v₀, v₁, v₂] := fun hli ↦
  linearIndependent_three_of_not_collinear_on_pg eV h0 h1 h2 hli ⟨l, hl, hp0, hp1, hp2⟩

/-! ### 2. Seven Mutually Orthogoval `PG(3, \mathbb{F}_2)` (Lines 398–405) -/

private def pow15At (i : ℕ) : ℕ :=
  if i < 7 then
    if i < 3 then
      if i == 0 then 1 else if i == 1 then 8 else 64
    else
      if i == 3 then 512 else if i == 4 then 9 else if i == 5 then 72 else 576
  else
    if i < 11 then
      if i == 7 then 521 else if i == 8 then 65 else if i == 9 then 520 else 73
    else
      if i == 11 then 584 else if i == 12 then 585 else if i == 13 then 577 else 513

private def dlog15At (i : ℕ) : ℕ :=
  if i < 8 then
    if i < 4 then
      if i == 0 then 0 else if i == 1 then 0 else if i == 2 then 1 else 4
    else
      if i == 4 then 2 else if i == 5 then 8 else if i == 6 then 5 else 10
  else
    if i < 12 then
      if i == 8 then 3 else if i == 9 then 14 else if i == 10 then 9 else 7
    else
      if i == 12 then 6 else if i == 13 then 13 else if i == 14 then 11 else 12

private def sigma15Fun (x : Fin 15) : Fin 15 :=
  match x.1 with
  | 0 => 4 | 4 => 5 | 5 => 6 | 6 => 2 | 2 => 10 | 10 => 7 | 7 => 0
  | 1 => 11 | 11 => 8 | 8 => 12 | 12 => 14 | 14 => 9 | 9 => 13 | 13 => 1
  | _ => x

/-- Explicit order-7 permutation `(0,4,5,6,2,10,7)(1,11,8,12,14,9,13)` on `Fin 15`
fixing `3` (`higher-dimensions.tex`, line 404). -/
def sigma15 : Equiv.Perm (Fin 15) where
  toFun := sigma15Fun
  invFun := sigma15Fun^[6]
  left_inv := by decide
  right_inv := by decide

lemma sigma15_def : (sigma15 : Fin 15 → Fin 15) = fun x ↦
    match x.1 with
    | 0 => 4 | 4 => 5 | 5 => 6 | 6 => 2 | 2 => 10 | 10 => 7 | 7 => 0
    | 1 => 11 | 11 => 8 | 8 => 12 | 12 => 14 | 14 => 9 | 9 => 13 | 13 => 1
    | _ => x := by rfl

@[simp] lemma sigma15_apply (x : Fin 15) : sigma15 x =
    match x.1 with
    | 0 => 4 | 4 => 5 | 5 => 6 | 6 => 2 | 2 => 10 | 10 => 7 | 7 => 0
    | 1 => 11 | 11 => 8 | 8 => 12 | 12 => 14 | 14 => 9 | 9 => 13 | 13 => 1
    | _ => x := by rfl

theorem sigma15_pow_seven : sigma15 ^ 7 = 1 := by
  ext x; simp only [Equiv.Perm.coe_pow, Equiv.Perm.coe_one, id_eq]
  change (sigma15Fun^[7] x).1 = x.1; revert x; decide

private def checkPG32Pair (k i j : ℕ) : Bool :=
  let sum := addPacked 2 8 4 (pow15At i) (pow15At j)
  let m := dlog15At (indexFromPack 2 8 4 sum)
  if h : i < 15 ∧ j < 15 ∧ m < 15 then
    (pow15At m == sum) &&
      hasNonzeroDet3 2 8
        (pow15At (sigma15Fun^[k] ⟨i, h.1⟩).1)
        (pow15At (sigma15Fun^[k] ⟨j, h.2.1⟩).1)
        (pow15At (sigma15Fun^[k] ⟨m, h.2.2⟩).1)
  else false

private lemma checkPG32Pair_spec {k i j : ℕ} (h : checkPG32Pair k i j = true) :
    let sum := addPacked 2 8 4 (pow15At i) (pow15At j)
    let m := dlog15At (indexFromPack 2 8 4 sum)
    ∃ (hi : i < 15) (hj : j < 15) (hm : m < 15),
      pow15At m = sum ∧
      hasNonzeroDet3 2 8
        (pow15At (sigma15Fun^[k] ⟨i, hi⟩).1)
        (pow15At (sigma15Fun^[k] ⟨j, hj⟩).1)
        (pow15At (sigma15Fun^[k] ⟨m, hm⟩).1) = true := by
  dsimp only
  dsimp only [checkPG32Pair] at h
  split_ifs at h with hbounds
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨hbounds.1, hbounds.2.1, hbounds.2.2, h.1, h.2⟩

private def checkPG32All (k : ℕ) : Bool :=
  allPow2 15 (fun i =>
    allPow2 15 (fun j => if i < j then checkPG32Pair k i j else true) 4 0) 4 0

private lemma pg32_irred : checkIrredPacked 2 8 4 9 2 = true := by decide
private lemma pg32_pows_ok : checkPowsSeq 2 8 4 9 15 4 pow15At = true := by decide
private lemma pg32_ord_ok :
    [(3, 1), (5, 1)].all (fun x ↦
      powPackedFast 2 8 4 9 (8 ^ 6) (8 ^ 2) 4 8 (15 / x.1) != 1) = true := by decide
private lemma pg32_check1 : checkPG32All 1 = true := by decide
private lemma pg32_check2 : checkPG32All 2 = true := by decide
private lemma pg32_check3 : checkPG32All 3 = true := by decide

private lemma isOrthomorphism_pg32_pow
    (hirr : Irreducible (kroneckerModPoly 2 8 4 9))
    (hpow_inj : ∀ a b : ℕ, a < 15 → b < 15 →
      (AdjoinRoot.root (kroneckerModPoly 2 8 4 9)) ^ a =
        (AdjoinRoot.root (kroneckerModPoly 2 8 4 9)) ^ b → a = b)
    (e15 : Fin 15 ≃ ℙ (ZMod 2) (AdjoinRoot (kroneckerModPoly 2 8 4 9)))
    (he15 : ∀ i : Fin 15, ∃ hne : (AdjoinRoot.root (kroneckerModPoly 2 8 4 9)) ^ i.1 ≠ 0,
      e15 i = Projectivization.mk (ZMod 2)
        ((AdjoinRoot.root (kroneckerModPoly 2 8 4 9)) ^ i.1) hne)
    (eV : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] AdjoinRoot (kroneckerModPoly 2 8 4 9))
    {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    (ProjectiveSpaceOn.ofLinearEquiv eV
      (Equiv.refl (ℙ (ZMod 2) (AdjoinRoot (kroneckerModPoly 2 8 4 9))))).IsOrthomorphism
      ((e15.permCongr sigma15) ^ k) := by
  have hirr_fact : Fact (Irreducible (kroneckerModPoly 2 8 4 9)) := ⟨hirr⟩
  let L := AdjoinRoot (kroneckerModPoly 2 8 4 9)
  let α : L := AdjoinRoot.root (kroneckerModPoly 2 8 4 9)
  have hα0 : α ≠ 0 := adjoinRoot_root_ne_zero hirr_fact (by omega)
  have he15' (i : Fin 15) :
      e15 i = Projectivization.mk (ZMod 2) (α ^ i.1) (pow_ne_zero _ hα0) := by
    obtain ⟨_, h⟩ := he15 i; exact h
  set S := ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ (ZMod 2) L))
  have hpows : ∀ j < 15, isNormPacked 2 8 4 (pow15At j) = true ∧
      Polynomial.aeval α (polyOfPacked 2 8 4 (pow15At j)) = α ^ j :=
    checkPowsSeq_spec (p := 2) (base := 8) (d := 4) (R := 9) (N := 15) (k := 4)
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega)
      pg32_pows_ok
  have hchk_k : checkPG32All k = true := by
    rcases hk with rfl | rfl | rfl
    · exact pg32_check1
    · exact pg32_check2
    · exact pg32_check3
  rw [ProjectiveSpaceOn.isOrthomorphism_iff]
  intro l₁ hl₁
  rw [ProjectiveSpaceOn.isCap_iff_forall_three_not_collinear]
  rintro ⟨_, _, _, ⟨p₀, hp₀l, rfl⟩, ⟨p₁, hp₁l, rfl⟩, ⟨p₂, hp₂l, rfl⟩,
    hq₀₁, hq₀₂, hq₁₂, l₂, hl₂, hq₀m, hq₁m, hq₂m⟩
  have hp₀₁ : p₀ ≠ p₁ := fun h ↦ hq₀₁ (congrArg _ h)
  have hp₀₂ : p₀ ≠ p₂ := fun h ↦ hq₀₂ (congrArg _ h)
  have hp₁₂ : p₁ ≠ p₂ := fun h ↦ hq₁₂ (congrArg _ h)
  obtain ⟨i₀, rfl⟩ := e15.surjective p₀
  obtain ⟨i₁, rfl⟩ := e15.surjective p₁
  obtain ⟨i₂, rfl⟩ := e15.surjective p₂
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ hp₀₁ (congrArg e15 h)
  have hi₀₂ : i₀ ≠ i₂ := fun h ↦ hp₀₂ (congrArg e15 h)
  have hi₁₂ : i₁ ≠ i₂ := fun h ↦ hp₁₂ (congrArg e15 h)
  have _ : CharP L 2 := (Algebra.charP_iff (ZMod 2) L 2).mp (ZMod.charP 2)
  have h2L : (2 : L) = 0 := CharP.cast_eq_zero L 2
  have hcol : ∀ {a b c : Fin 15}, a ≠ b → a ≠ c → b ≠ c →
      e15 a ∈ l₁ → e15 b ∈ l₁ → e15 c ∈ l₁ →
      a < b → α ^ c.1 = α ^ a.1 + α ^ b.1 := by
    intro a b c hab hac hbc ha hb hc _
    have hnd := not_linearIndependent_of_mem_line eV hl₁ (pow_ne_zero _ hα0) (pow_ne_zero _ hα0)
      (pow_ne_zero _ hα0) (he15' a ▸ ha) (he15' b ▸ hb) (he15' c ▸ hc)
    obtain ⟨g, hgsum, idx, hgidx⟩ := Fintype.not_linearIndependent_iff.mp hnd
    rw [Fin.sum_univ_three] at hgsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hgsum
    have hz2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    have hpair_ne : ∀ {x y : Fin 15}, x ≠ y → α ^ x.1 + α ^ y.1 ≠ 0 := fun {x y} hxy heq ↦ by
      apply hxy; apply Fin.ext; apply hpow_inj x.1 y.1 x.2 y.2
      have h20 : (α ^ x.1 + α ^ y.1 : L) = α ^ x.1 - α ^ y.1 := by
        linear_combination (α ^ y.1) * h2L
      exact sub_eq_zero.mp (h20 ▸ heq)
    rcases hz2 (g 0) with h0 | h0 <;> rcases hz2 (g 1) with h1 | h1 <;>
      rcases hz2 (g 2) with h2 | h2
    · fin_cases idx <;> simp_all
    · simp [h0, h1, h2, pow_ne_zero _ hα0] at hgsum
    · simp [h0, h1, h2, pow_ne_zero _ hα0] at hgsum
    · simp only [h0, h1, h2, zero_smul, one_smul, zero_add] at hgsum
      exact absurd hgsum (hpair_ne hbc)
    · simp [h0, h1, h2, pow_ne_zero _ hα0] at hgsum
    · simp only [h0, h1, h2, zero_smul, one_smul, add_zero] at hgsum
      exact absurd hgsum (hpair_ne hac)
    · simp only [h0, h1, h2, zero_smul, one_smul, add_zero] at hgsum
      exact absurd hgsum (hpair_ne hab)
    · simp only [h0, h1, h2, one_smul] at hgsum
      linear_combination (α ^ c.1) * h2L - hgsum
  have hordered : ∃ a b c : Fin 15, a < b ∧ c ≠ a ∧ c ≠ b ∧
      α ^ c.1 = α ^ a.1 + α ^ b.1 ∧
      ((e15.permCongr sigma15) ^ k) (e15 a) ∈ l₂ ∧
      ((e15.permCongr sigma15) ^ k) (e15 b) ∈ l₂ ∧
      ((e15.permCongr sigma15) ^ k) (e15 c) ∈ l₂ := by
    rcases lt_trichotomy i₀ i₁ with hlt | heq | hgt
    · exact ⟨i₀, i₁, i₂, hlt, hi₀₂.symm, hi₁₂.symm,
        hcol hi₀₁ hi₀₂ hi₁₂ hp₀l hp₁l hp₂l hlt, hq₀m, hq₁m, hq₂m⟩
    · exact absurd heq hi₀₁
    · exact ⟨i₁, i₀, i₂, hgt, hi₁₂.symm, hi₀₂.symm,
        hcol hi₀₁.symm hi₁₂ hi₀₂ hp₁l hp₀l hp₂l hgt, hq₁m, hq₀m, hq₂m⟩
  obtain ⟨a, b, c, hab, -, -, hsum_pow, ha2, hb2, hc2⟩ := hordered
  let sum := addPacked 2 8 4 (pow15At a.1) (pow15At b.1)
  let m := dlog15At (indexFromPack 2 8 4 sum)
  have hi_chk := allPow2_iff_forall (by decide : 15 ≤ 2 ^ 4) hchk_k a.1 a.2
  have hj_chk := allPow2_iff_forall (by decide : 15 ≤ 2 ^ 4) hi_chk b.1 b.2
  have hstep : checkPG32Pair k a.1 b.1 = true := by
    have hab' : a.1 < b.1 := hab
    rwa [ite_eq_left_iff.mpr fun h ↦ absurd hab' h] at hj_chk
  obtain ⟨hi_lt, hj_lt, hm_lt, hm_eq, hdet⟩ := checkPG32Pair_spec hstep
  have ha_spec := hpows a.1 a.2
  have hb_spec := hpows b.1 b.2
  have hc_spec := hpows c.1 c.2
  have hm_spec := hpows m hm_lt
  have hadd := addPacked_spec (p := 2) (base := 8) (d := 4) (by omega) (by omega) (by omega)
    ha_spec.1 hb_spec.1
  have hsum_ev : Polynomial.aeval α (polyOfPacked 2 8 4 sum) = α ^ c.1 := by
    change Polynomial.aeval α (polyOfPacked 2 8 4 (addPacked 2 8 4 (pow15At a.1) (pow15At b.1))) = _
    rw [hadd.2, map_add, ha_spec.2, hb_spec.2, hsum_pow]
  have hcm_eq : c.1 = m := hpow_inj c.1 m c.2 hm_lt (by
    rw [← hc_spec.2, ← hm_spec.2, hm_eq, hsum_ev, hc_spec.2])
  have hperm (x : Fin 15) :
      ((e15.permCongr sigma15) ^ k) (e15 x) = e15 (sigma15Fun^[k] x) := by
    rw [permCongr_pow_eq, Equiv.permCongr_apply, e15.symm_apply_apply,
      ← Equiv.Perm.iterate_eq_pow]
    rfl
  rw [hperm a] at ha2; rw [hperm b] at hb2; rw [hperm c] at hc2
  let a' := sigma15Fun^[k] a; let b' := sigma15Fun^[k] b; let c' := sigma15Fun^[k] c
  have hcm_fin : c = ⟨m, hm_lt⟩ := Fin.ext hcm_eq
  have hdet' : hasNonzeroDet3 2 8 (pow15At a'.1) (pow15At b'.1) (pow15At c'.1) = true := by
    have hc'_eq : c'.1 = (sigma15Fun^[k] ⟨m, hm_lt⟩).1 := by simp [c', hcm_fin]
    rw [hc'_eq]; exact hdet
  have hli := linearIndependent_of_hasNonzeroDet3 (p := 2) (base := 8) (R := 9) hirr hdet'
  have ha'_ev := (hpows a'.1 a'.2).2
  have hb'_ev := (hpows b'.1 b'.2).2
  have hc'_ev := (hpows c'.1 c'.2).2
  rw [ha'_ev, hb'_ev, hc'_ev] at hli
  exact linearIndependent_three_of_not_collinear_on_pg eV
    (pow_ne_zero _ hα0) (pow_ne_zero _ hα0) (pow_ne_zero _ hα0) hli
    ⟨l₂, hl₂, by simpa [he15', a'] using ha2, by simpa [he15', b'] using hb2,
      by simpa [he15', c'] using hc2⟩

/-- **Lemma (lines 398–405, $\mathrm{PG}(3, F)$)**: over any finite field `F` of cardinality `2`,
there exists a set of `7` mutually orthogoval $\mathrm{PG}(3, F)$ spaces on `ℙ F (Fin 4 → F)`. -/
theorem exists_seven_isMutuallyOrthogoval_pg_three_f2_of_card
    {F : Type*} [Field F] [Finite F] (hF : Nat.card F = 2) :
    ∃ calS : Finset (ProjectiveSpaceOn F 3 (ℙ F (Fin 4 → F))),
      calS.card = 7 ∧
      ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn F 3 (ℙ F (Fin 4 → F)))) := by
  have hirr_fact : Fact (Irreducible (kroneckerModPoly 2 8 4 9)) :=
    adjoinRoot_fact_irred (by decide) (by omega) (by decide) (by decide) pg32_irred
  let L := AdjoinRoot (kroneckerModPoly 2 8 4 9)
  have _ : FiniteDimensional (ZMod 2) L :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis (kroneckerModPoly_monic (p := 2)).ne_zero).basis
  have _ : Finite L := Module.finite_of_finite (ZMod 2)
  let α : L := AdjoinRoot.root (kroneckerModPoly 2 8 4 9)
  have hα0 : α ≠ 0 := adjoinRoot_root_ne_zero hirr_fact (by omega)
  have hord := adjoinRoot_orderOf_root_eq (p := 2) (base := 8) (d := 4) (R := 9) (fuel := 4)
    hirr_fact (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    [(3, 1), (5, 1)] (by decide) (by decide) pg32_ord_ok
  have hpow_inj : ∀ a b : ℕ, a < 15 → b < 15 → α ^ a = α ^ b → a = b := fun a b ha hb heq ↦ by
    let u : Lˣ := Units.mk0 α hα0
    have hu : u ^ a = u ^ b := by ext; exact heq
    have hord15 : orderOf u = 15 := hord
    exact pow_eq_pow_of_lt_orderOf u (hord15 ▸ ha) (hord15 ▸ hb) hu
  let pt : Fin 15 → ℙ (ZMod 2) L :=
    fun i ↦ Projectivization.mk (ZMod 2) (α ^ i.1) (pow_ne_zero _ hα0)
  have hinj : Function.Injective pt := by
    intro i j hij
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' (ZMod 2) _ _ _ _).mp hij
    have hc0 : c ≠ 0 := fun h0 ↦ pow_ne_zero _ hα0 (by rw [← hc, h0, zero_smul])
    have hc1 : c = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) c hc0
    rw [hc1, one_smul] at hc
    exact Fin.ext (hpow_inj j.1 i.1 j.2 i.2 hc).symm
  let _ : Fintype (ℙ (ZMod 2) L) := Fintype.ofFinite _
  have hcard : Fintype.card (Fin 15) = Fintype.card (ℙ (ZMod 2) L) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank (ZMod 2) L (adjoinRoot_finrank (by omega)), Nat.card_zmod]
    norm_num [Finset.sum_range_succ]
  let e15 : Fin 15 ≃ ℙ (ZMod 2) L :=
    Equiv.ofBijective pt ((Fintype.bijective_iff_injective_and_card pt).mpr ⟨hinj, hcard⟩)
  have he15 (i : Fin 15) : ∃ hne : α ^ i.1 ≠ 0,
      e15 i = Projectivization.mk (ZMod 2) (α ^ i.1) hne := ⟨pow_ne_zero _ hα0, rfl⟩
  let eV : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] L := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fin_fun, adjoinRoot_finrank (by omega)])
  let S := ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ (ZMod 2) L))
  let f : Equiv.Perm (ℙ (ZMod 2) L) := e15.permCongr sigma15
  have hf7 : f ^ 7 = 1 := by
    rw [permCongr_pow_eq, sigma15_pow_seven, permCongr_one_eq]
  have horth_all : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → S.IsOrthomorphism (f ^ k) := by
    intro k hk1 hk6
    have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isOrthomorphism_pg32_pow hirr_fact.out hpow_inj e15 he15 eV (Or.inl rfl)
    · exact isOrthomorphism_pg32_pow hirr_fact.out hpow_inj e15 he15 eV (Or.inr (Or.inl rfl))
    · exact isOrthomorphism_pg32_pow hirr_fact.out hpow_inj e15 he15 eV (Or.inr (Or.inr rfl))
    · have hinv : f ^ 4 = (f ^ 3)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← pow_add]; exact hf7
      rw [hinv, ProjectiveSpaceOn.isOrthomorphism_inv_iff]
      exact isOrthomorphism_pg32_pow hirr_fact.out hpow_inj e15 he15 eV (Or.inr (Or.inr rfl))
    · have hinv : f ^ 5 = (f ^ 2)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← pow_add]; exact hf7
      rw [hinv, ProjectiveSpaceOn.isOrthomorphism_inv_iff]
      exact isOrthomorphism_pg32_pow hirr_fact.out hpow_inj e15 he15 eV (Or.inr (Or.inl rfl))
    · have hinv : f ^ 6 = (f ^ 1)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← pow_add]; exact hf7
      rw [hinv, ProjectiveSpaceOn.isOrthomorphism_inv_iff]
      exact isOrthomorphism_pg32_pow hirr_fact.out hpow_inj e15 he15 eV (Or.inl rfl)
  obtain ⟨calS₀, hcard₀, -, hmut₀⟩ :=
    S.exists_finset_isMutuallyOrthogoval_pow_smul_of_one_le (f := f) (n := 6) (by omega) horth_all
  have hpgZ := ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_of_equiv
    (Projectivization.mapEquiv eV).symm hcard₀ hmut₀
  exact exists_finset_isMutuallyOrthogoval_pg_of_card_eq (by simpa using hF.symm) hpgZ

/-- Point-set transport form of `exists_seven_isMutuallyOrthogoval_pg_three_f2_of_card`. -/
theorem exists_seven_isMutuallyOrthogoval_pg_three_f2_on
    {F X : Type*} [Field F] [Finite F] (hF : Nat.card F = 2) (eX : ℙ F (Fin 4 → F) ≃ X) :
    ∃ calS : Finset (ProjectiveSpaceOn F 3 X),
      calS.card = 7 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn F 3 X)) :=
  let ⟨_, hcard, hmut⟩ := exists_seven_isMutuallyOrthogoval_pg_three_f2_of_card hF
  ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_of_equiv eX hcard hmut

/-- Seven mutually orthogoval $\mathrm{PG}(3, \mathbb{F}_2)$ spaces on `GaloisField 2 1`. -/
theorem exists_seven_isMutuallyOrthogoval_pg_three_galoisField :
    ∃ calS : Finset (ProjectiveSpaceOn (GaloisField 2 1) 3 (ℙ (GaloisField 2 1)
      (Fin 4 → GaloisField 2 1))),
      calS.card = 7 ∧
      ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn (GaloisField 2 1) 3 (ℙ (GaloisField 2 1)
          (Fin 4 → GaloisField 2 1)))) :=
  exists_seven_isMutuallyOrthogoval_pg_three_f2_of_card
    (by rw [GaloisField.card 2 1 one_ne_zero, pow_one])

/-! ### 3. Erratum 3: Failure of $z^5 + z + 1$ and $z^4 + z^3 + 1$ at Line 402 -/

private lemma charP_two_of_card_16 {L : Type*} [Field L] [Finite L] (hL : Nat.card L = 16) :
    CharP L 2 := by
  let _ : Fintype L := Fintype.ofFinite L
  obtain ⟨q, hq_char⟩ := CharP.exists L
  have hcard' : Fintype.card L = 16 := by simpa [Nat.card_eq_fintype_card] using hL
  obtain ⟨m, hq_prime, hqm⟩ := FiniteField.card L q
  have hdvd : q ∣ 2 ^ 4 := by
    rw [← show 16 = 2 ^ 4 by norm_num, ← hcard', hqm]; exact dvd_pow_self q m.ne_zero
  have hq2 : (2 : ℕ) = q :=
    (Nat.prime_two.dvd_iff_eq hq_prime.ne_one).mp (hq_prime.dvd_of_dvd_pow hdvd)
  rwa [hq2]

/-- **Erratum 3 (factorization)**: over `ZMod 2`, the polynomial `X ^ 5 + X + 1` printed at line
402 factors as `(X ^ 2 + X + 1) * (X ^ 3 + X ^ 2 + 1)`. -/
theorem X_pow_five_add_X_add_one_factor :
    (Polynomial.X ^ 5 + Polynomial.X + 1 : (ZMod 2)[X]) =
      (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← Polynomial.C_ofNat, show (2 : ZMod 2) = 0 by decide, map_zero]
  calc (Polynomial.X ^ 5 + Polynomial.X + 1 : (ZMod 2)[X])
      = (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) -
          2 * (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2) := by ring
    _ = (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) := by
        rw [h2, zero_mul, sub_zero]

/-- **Erratum 3 (reducibility)**: `X ^ 5 + X + 1` is not irreducible over `ZMod 2`. -/
theorem not_irreducible_X_pow_five_add_X_add_one :
    ¬ Irreducible (Polynomial.X ^ 5 + Polynomial.X + 1 : (ZMod 2)[X]) := by
  intro hirr
  rw [X_pow_five_add_X_add_one_factor] at hirr
  have hnu1 : ¬ IsUnit (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]) := by
    intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]).natDegree = 2 := by
      compute_degree!
    omega
  have hnu2 : ¬ IsUnit (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : (ZMod 2)[X]) := by
    intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h3 : (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 3 := by
      compute_degree!
    omega
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · exact hnu1 hu
  · exact hnu2 hu

/-- **Erratum 3 (element order)**: in any field `L` of cardinality `16`, every root `z : L` of
`z ^ 5 + z + 1 = 0` satisfies `z ^ 3 = 1` (hence fails to have multiplicative order `15`). -/
theorem pow_three_eq_one_of_pow_five_add_self_add_one_eq_zero
    {L : Type*} [Field L] [Finite L] (hL : Nat.card L = 16) {z : L} (hz : z ^ 5 + z + 1 = 0) :
    z ^ 3 = 1 := by
  have _ : CharP L 2 := charP_two_of_card_16 hL
  have h2 : (2 : L) = 0 := CharP.cast_eq_zero L 2
  have hfac : (z ^ 2 + z + 1) * (z ^ 3 + z ^ 2 + 1) = 0 := by
    calc (z ^ 2 + z + 1) * (z ^ 3 + z ^ 2 + 1)
        = (z ^ 5 + z + 1) + 2 * (z ^ 4 + z ^ 3 + z ^ 2) := by ring
      _ = 0 := by rw [hz, h2, zero_mul, add_zero]
  have hquad : z ^ 2 + z + 1 = 0 := by
    rcases mul_eq_zero.mp hfac with hq | hcub
    · exact hq
    · exfalso
      have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0] at hcub; norm_num at hcub
      have hz7 : z ^ 7 = 1 := by
        have h : z ^ 7 - 1 = (z ^ 4 + z ^ 3 + z ^ 2 + 1) * (z ^ 3 + z ^ 2 + 1) -
            2 * (z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + 1) := by ring
        rw [hcub, mul_zero, h2, zero_mul, sub_zero] at h
        exact sub_eq_zero.mp h
      have hz15 : z ^ 15 = 1 := by
        let _ : Fintype L := Fintype.ofFinite L
        have hc : Fintype.card L - 1 = 15 := by rw [← Nat.card_eq_fintype_card, hL]
        rw [← hc]; exact FiniteField.pow_card_sub_one_eq_one z hz0
      have hz1 : z = 1 := by
        calc z = 1 ^ 2 * z := by ring
          _ = (z ^ 7) ^ 2 * z := by rw [hz7]
          _ = z ^ 15 := by ring
          _ = 1 := hz15
      rw [hz1] at hcub
      have h3 : (1 ^ 3 + 1 ^ 2 + 1 : L) = 1 := by linear_combination h2
      rw [h3] at hcub
      exact one_ne_zero hcub
  have hcub1 : z ^ 3 - 1 = 0 := by
    calc z ^ 3 - 1 = (z - 1) * (z ^ 2 + z + 1) := by ring
      _ = 0 := by rw [hquad, mul_zero]
  exact sub_eq_zero.mp hcub1

/-- **Erratum 3 (non-injectivity)**: in any field `L` of cardinality `16` with `z ^ 5 + z + 1 = 0`,
`i ↦ z ^ i.1` on `Fin 15` is not injective (`z ^ 0 = z ^ 3`). -/
theorem not_injective_zpow_of_pow_five_add_self_add_one_eq_zero
    {L : Type*} [Field L] [Finite L] (hL : Nat.card L = 16) {z : L} (hz : z ^ 5 + z + 1 = 0) :
    ¬ Function.Injective (fun i : Fin 15 ↦ z ^ i.1) := by
  intro hinj
  have h3 := pow_three_eq_one_of_pow_five_add_self_add_one_eq_zero hL hz
  have heq : (fun i : Fin 15 ↦ z ^ i.1) 0 = (fun i : Fin 15 ↦ z ^ i.1) 3 := by
    simpa using h3.symm
  exact absurd (hinj heq) (by decide)

/-- Projective non-injectivity form of `not_injective_zpow_of_pow_five_add_self_add_one_eq_zero`. -/
theorem not_injective_mk_zpow_of_pow_five_add_self_add_one_eq_zero
    {F L : Type*} [Field F] [Field L] [Finite L] [Algebra F L]
    (hL : Nat.card L = 16) {z : L} (hz : z ^ 5 + z + 1 = 0)
    (hpow_ne : ∀ i : Fin 15, z ^ i.1 ≠ 0) :
    ¬ Function.Injective (fun i : Fin 15 ↦ Projectivization.mk F (z ^ i.1) (hpow_ne i)) := by
  intro hinj
  have h3 := pow_three_eq_one_of_pow_five_add_self_add_one_eq_zero hL hz
  have heq : Projectivization.mk F (z ^ (0 : Fin 15).1) (hpow_ne 0) =
      Projectivization.mk F (z ^ (3 : Fin 15).1) (hpow_ne 3) := by
    refine (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, ?_⟩
    simpa using h3
  exact absurd (hinj heq) (by decide)

private lemma rev_irred : checkIrredPacked 2 8 4 513 2 = true := by decide
private lemma rev_ord_ok :
    [(3, 1), (5, 1)].all (fun x ↦
      powPackedFast 2 8 4 513 (8 ^ 6) (8 ^ 2) 4 8 (15 / x.1) != 1) = true := by decide

/-- **Erratum 3 (reversed primitive polynomial failure, general field form)**: for any field `L`
of cardinality `16` over `ZMod 2` and root `z : L` of `z ^ 4 + z ^ 3 + 1 = 0`, `{10, 13, 14}`
and its `sigma15`-image `{7, 1, 9}` are both collinear, so `sigma15` is not an orthomorphism. -/
theorem not_isOrthomorphism_sigma15_of_rev_poly_of_root
    {L : Type*} [Field L] [Finite L] [Algebra (ZMod 2) L]
    (hL : Nat.card L = 16) {z : L} (hz : z ^ 4 + z ^ 3 + 1 = 0)
    (eV : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] L)
    (e15 : Fin 15 ≃ ℙ (ZMod 2) L)
    (he15 : ∀ i : Fin 15, ∃ hne : z ^ i.1 ≠ 0,
      e15 i = Projectivization.mk (ZMod 2) (z ^ i.1) hne) :
    ¬ (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ (ZMod 2) L))).IsOrthomorphism
        (e15.permCongr sigma15) := by
  intro horth
  have _ : CharP L 2 := charP_two_of_card_16 hL
  have h2L : (2 : L) = 0 := CharP.cast_eq_zero L 2
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0] at hz; norm_num at hz
  have h10_13_14 : z ^ 10 + z ^ 13 + z ^ 14 = 0 := by linear_combination z ^ 10 * hz
  have h7_1_9 : z ^ 7 + z ^ 1 + z ^ 9 = 0 := by
    calc z ^ 7 + z ^ 1 + z ^ 9
        = z * (z ^ 4 + z ^ 3 + 1) ^ 2 - 2 * z * (z ^ 7 + z ^ 4 + z ^ 3) := by ring
      _ = 0 := by rw [hz, h2L]; ring
  let S := ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ (ZMod 2) L))
  have hline (x0 x1 x2 : Fin 15) (hx01 : x0 ≠ x1) (hsum : z ^ x0.1 + z ^ x1.1 + z ^ x2.1 = 0) :
      ∃ l ∈ S.lines, e15 x0 ∈ l ∧ e15 x1 ∈ l ∧ e15 x2 ∈ l := by
    let W := Projectivization.joinLine (e15 x0) (e15 x1)
    have hWdim : Module.finrank (ZMod 2) W.submodule = 2 :=
      Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr (e15.injective.ne hx01)
    obtain ⟨hne0, he0⟩ := he15 x0
    obtain ⟨hne1, he1⟩ := he15 x1
    obtain ⟨hne2, he2⟩ := he15 x2
    refine ⟨(W : Set (ℙ (ZMod 2) L)), ?_,
      Projectivization.mem_joinLine_left _ _, Projectivization.mem_joinLine_right _ _, ?_⟩
    · rw [ProjectiveSpaceOn.lines_eq_flatsOfRank_two,
        ProjectiveSpaceOn.mem_flatsOfRank_ofLinearEquiv_iff]
      exact ⟨W, hWdim, by simp⟩
    · have h0m : Projectivization.mk (ZMod 2) (z ^ x0.1) hne0 ∈ W := by
        rw [← he0]; exact Projectivization.mem_joinLine_left (e15 x0) (e15 x1)
      have h1m : Projectivization.mk (ZMod 2) (z ^ x1.1) hne1 ∈ W := by
        rw [← he1]; exact Projectivization.mem_joinLine_right (e15 x0) (e15 x1)
      have h0W : z ^ x0.1 ∈ W.submodule := (W.mem_submodule_iff hne0).mpr h0m
      have h1W : z ^ x1.1 ∈ W.submodule := (W.mem_submodule_iff hne1).mpr h1m
      have h2eq : z ^ x2.1 = z ^ x0.1 + z ^ x1.1 := by
        linear_combination (z ^ x2.1) * h2L - hsum
      have h2W : z ^ x2.1 ∈ W.submodule := h2eq ▸ W.submodule.add_mem h0W h1W
      have h2m : Projectivization.mk (ZMod 2) (z ^ x2.1) hne2 ∈ W :=
        (W.mem_submodule_iff hne2).mp h2W
      rwa [← he2] at h2m
  obtain ⟨l₁, hl₁, ha10, ha13, ha14⟩ := hline 10 13 14 (by decide) h10_13_14
  obtain ⟨l₂, hl₂, hb7, hb1, hb9⟩ := hline 7 1 9 (by decide) h7_1_9
  have hsig10 : (e15.permCongr sigma15) (e15 10) = e15 7 := by
    rw [Equiv.permCongr_apply, e15.symm_apply_apply]; rfl
  have hsig13 : (e15.permCongr sigma15) (e15 13) = e15 1 := by
    rw [Equiv.permCongr_apply, e15.symm_apply_apply]; rfl
  have hsig14 : (e15.permCongr sigma15) (e15 14) = e15 9 := by
    rw [Equiv.permCongr_apply, e15.symm_apply_apply]; rfl
  have hcap := (ProjectiveSpaceOn.isCap_iff_forall_three_not_collinear.mp (horth l₁ hl₁))
  exact hcap ⟨e15 7, e15 1, e15 9,
    ⟨e15 10, ha10, hsig10⟩, ⟨e15 13, ha13, hsig13⟩, ⟨e15 14, ha14, hsig14⟩,
    e15.injective.ne (by decide), e15.injective.ne (by decide), e15.injective.ne (by decide),
    l₂, hl₂, hb7, hb1, hb9⟩

/-- **Erratum 3 (reversed primitive polynomial witness)**: there exists a field `L` of cardinality
`16` over `ZMod 2` and root `z : L` of `z ^ 4 + z ^ 3 + 1 = 0` whose induced bijection
`e15 : Fin 15 ≃ ℙ (ZMod 2) L` fails to make `sigma15` an orthomorphism. -/
theorem not_isOrthomorphism_sigma15_of_rev_poly :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra (ZMod 2) L)
      (eV : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] L) (e15 : Fin 15 ≃ ℙ (ZMod 2) L) (z : L),
      z ^ 4 + z ^ 3 + 1 = 0 ∧
      (∀ i : Fin 15, ∃ hne : z ^ i.1 ≠ 0,
        e15 i = Projectivization.mk (ZMod 2) (z ^ i.1) hne) ∧
      ¬ (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ (ZMod 2) L))).IsOrthomorphism
          (e15.permCongr sigma15) := by
  have hirr_fact : Fact (Irreducible (kroneckerModPoly 2 8 4 513)) :=
    adjoinRoot_fact_irred (by decide) (by omega) (by decide) (by decide) rev_irred
  let L := AdjoinRoot (kroneckerModPoly 2 8 4 513)
  have _ : FiniteDimensional (ZMod 2) L :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis (kroneckerModPoly_monic (p := 2)).ne_zero).basis
  have _ : Finite L := Module.finite_of_finite (ZMod 2)
  let α : L := AdjoinRoot.root (kroneckerModPoly 2 8 4 513)
  have hα0 : α ≠ 0 := adjoinRoot_root_ne_zero hirr_fact (by omega)
  have hLcard : Nat.card L = 16 := by rw [adjoinRoot_natCard (by omega)]; norm_num
  have hord := adjoinRoot_orderOf_root_eq (p := 2) (base := 8) (d := 4) (R := 513) (fuel := 4)
    hirr_fact (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    [(3, 1), (5, 1)] (by decide) (by decide) rev_ord_ok
  have hpoly513 : polyOfPacked 2 8 4 513 = 1 + Polynomial.X ^ 3 := by
    rw [polyOfPacked_eq_sum]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, limb_def]
    norm_num
  have hkr : kroneckerModPoly 2 8 4 513 = Polynomial.X ^ 4 - (1 + Polynomial.X ^ 3) := by
    rw [kroneckerModPoly_def, hpoly513]
  have hα_root : α ^ 4 + α ^ 3 + 1 = 0 := by
    have h0 :
        Polynomial.aeval α ((Polynomial.X ^ 4 - (1 + Polynomial.X ^ 3)) : (ZMod 2)[X]) = 0 := by
      rw [← hkr, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simp only [map_sub, map_pow, map_add, map_one, Polynomial.aeval_X] at h0
    have _ : CharP L 2 := (Algebra.charP_iff (ZMod 2) L 2).mp (ZMod.charP 2)
    have h2L : (2 : L) = 0 := CharP.cast_eq_zero L 2
    linear_combination (α ^ 3 + 1) * h2L + h0
  let pt : Fin 15 → ℙ (ZMod 2) L :=
    fun i ↦ Projectivization.mk (ZMod 2) (α ^ i.1) (pow_ne_zero _ hα0)
  have hinj : Function.Injective pt := by
    intro i j hij
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' (ZMod 2) _ _ _ _).mp hij
    have hc0 : c ≠ 0 := fun h0 ↦ pow_ne_zero _ hα0 (by rw [← hc, h0, zero_smul])
    have hc1 : c = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) c hc0
    rw [hc1, one_smul] at hc
    let u : Lˣ := Units.mk0 α hα0
    have hu : u ^ j.1 = u ^ i.1 := by ext; exact hc
    have hord15 : orderOf u = 15 := hord
    exact Fin.ext (pow_eq_pow_of_lt_orderOf u (by rw [hord15]; exact j.2)
      (by rw [hord15]; exact i.2) hu).symm
  let _ : Fintype (ℙ (ZMod 2) L) := Fintype.ofFinite _
  have hcard : Fintype.card (Fin 15) = Fintype.card (ℙ (ZMod 2) L) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank (ZMod 2) L (adjoinRoot_finrank (by omega)), Nat.card_zmod]
    norm_num [Finset.sum_range_succ]
  let e15 : Fin 15 ≃ ℙ (ZMod 2) L :=
    Equiv.ofBijective pt ((Fintype.bijective_iff_injective_and_card pt).mpr ⟨hinj, hcard⟩)
  let eV : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] L := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fin_fun, adjoinRoot_finrank (by omega)])
  exact ⟨L, inferInstance, inferInstance, inferInstance, eV, e15, α, hα_root,
    fun _ ↦ ⟨pow_ne_zero _ hα0, rfl⟩,
    not_isOrthomorphism_sigma15_of_rev_poly_of_root hLcard hα_root eV e15
      fun _ ↦ ⟨pow_ne_zero _ hα0, rfl⟩⟩

/-! ### 4. Pair of Orthogoval `PG(3, \mathbb{F}_3)` (`\label{thm:lo-pg3-f3}`, Lines 407–416) -/

private def pow40At (i : ℕ) : ℕ :=
  if i < 20 then
    if i < 10 then
      if i < 5 then
        if i < 2 then
          if i == 0 then 1 else 32
        else
          if i == 2 then 1024 else if i == 3 then 32768 else 32769
      else
        if i < 7 then
          if i == 5 then 32801 else 33825
        else
          if i == 7 then 66593 else if i == 8 then 1058 else 33856
    else
      if i < 15 then
        if i < 12 then
          if i == 10 then 67585 else 32802
        else
          if i == 12 then 33857 else if i == 13 then 67617 else 33826
      else
        if i < 17 then
          if i == 15 then 66625 else 2082
        else
          if i == 17 then 66624 else if i == 18 then 2050 else 65600
  else
    if i < 30 then
      if i < 25 then
        if i < 22 then
          if i == 20 then 67586 else 32834
        else
          if i == 22 then 34881 else if i == 23 then 2081 else 66592
      else
        if i < 27 then
          if i == 25 then 1026 else 32832
        else
          if i == 27 then 34817 else if i == 28 then 33 else 1056
    else
      if i < 35 then
        if i < 32 then
          if i == 30 then 33792 else 65537
        else
          if i == 32 then 65570 else if i == 33 then 66626 else 2114
      else
        if i < 37 then
          if i == 35 then 67648 else 34818
        else
          if i == 37 then 65 else if i == 38 then 2080 else 66560

private def dlog40At (i : ℕ) : ℕ :=
  if i < 40 then
    if i < 20 then
      if i < 10 then
        if i < 5 then
          if i < 2 then
            if i == 0 then 0 else 0
          else
            if i == 2 then 0 else if i == 3 then 1 else 28
        else
          if i < 7 then
            if i == 5 then 37 else 1
          else
            if i == 7 then 37 else if i == 8 then 28 else 2
      else
        if i < 15 then
          if i < 12 then
            if i == 10 then 18 else 25
          else
            if i == 12 then 29 else if i == 13 then 34 else 8
        else
          if i < 17 then
            if i == 15 then 38 else 16
          else
            if i == 17 then 23 else if i == 18 then 2 else 25
    else
      if i < 30 then
        if i < 25 then
          if i < 22 then
            if i == 20 then 18 else 38
          else
            if i == 22 then 23 else if i == 23 then 16 else 29
        else
          if i < 27 then
            if i == 25 then 8 else 34
          else
            if i == 27 then 3 else if i == 28 then 4 else 31
      else
        if i < 35 then
          if i < 32 then
            if i == 30 then 19 else 5
          else
            if i == 32 then 11 else if i == 33 then 26 else 32
        else
          if i < 37 then
            if i == 35 then 21 else 30
          else
            if i == 37 then 20 else if i == 38 then 10 else 35
  else
    if i < 60 then
      if i < 50 then
        if i < 45 then
          if i < 42 then
            if i == 40 then 6 else 14
          else
            if i == 42 then 9 else if i == 43 then 12 else 13
        else
          if i < 47 then
            if i == 45 then 39 else 27
          else
            if i == 47 then 36 else if i == 48 then 17 else 33
      else
        if i < 55 then
          if i < 52 then
            if i == 50 then 15 else 24
          else
            if i == 52 then 22 else if i == 53 then 7 else 3
        else
          if i < 57 then
            if i == 55 then 31 else 4
          else
            if i == 57 then 26 else if i == 58 then 21 else 32
    else
      if i < 70 then
        if i < 65 then
          if i < 62 then
            if i == 60 then 19 else 11
          else
            if i == 62 then 5 else if i == 63 then 39 else 36
        else
          if i < 67 then
            if i == 65 then 27 else 24
          else
            if i == 67 then 7 else if i == 68 then 22 else 17
      else
        if i < 75 then
          if i < 72 then
            if i == 70 then 15 else 33
          else
            if i == 72 then 30 else if i == 73 then 10 else 20
        else
          if i < 78 then
            if i == 75 then 9 else if i == 76 then 13 else 12
          else
            if i == 78 then 35 else if i == 79 then 14 else 6

private def sigma40Fun (x : Fin 40) : Fin 40 :=
  match x.1 with
  | 0 => 16 | 16 => 10 | 10 => 22 | 22 => 4 | 4 => 24 | 24 => 37 | 37 => 6 | 6 => 18
  | 18 => 13 | 13 => 21 | 21 => 36 | 36 => 28 | 28 => 31 | 31 => 34 | 34 => 32 | 32 => 33
  | 33 => 2 | 2 => 27 | 27 => 9 | 9 => 5 | 5 => 17 | 17 => 38 | 38 => 23 | 23 => 11
  | 11 => 15 | 15 => 14 | 14 => 12 | 12 => 8 | 8 => 20 | 20 => 35 | 35 => 19 | 19 => 25
  | 25 => 1 | 1 => 3 | 3 => 29 | 29 => 0
  | 7 => 26 | 26 => 30 | 30 => 7
  | _ => x

private def sigma40InvFun (x : Fin 40) : Fin 40 :=
  match x.1 with
  | 16 => 0 | 10 => 16 | 22 => 10 | 4 => 22 | 24 => 4 | 37 => 24 | 6 => 37 | 18 => 6
  | 13 => 18 | 21 => 13 | 36 => 21 | 28 => 36 | 31 => 28 | 34 => 31 | 32 => 34 | 33 => 32
  | 2 => 33 | 27 => 2 | 9 => 27 | 5 => 9 | 17 => 5 | 38 => 17 | 23 => 38 | 11 => 23
  | 15 => 11 | 14 => 15 | 12 => 14 | 8 => 12 | 20 => 8 | 35 => 20 | 19 => 35 | 25 => 19
  | 1 => 25 | 3 => 1 | 29 => 3 | 0 => 29
  | 26 => 7 | 30 => 26 | 7 => 30
  | _ => x

/-- Explicit permutation on `Fin 40` from `\label{thm:lo-pg3-f3}` (`higher-dimensions.tex`,
lines 413–414) with 36-cycle `(0,16,...,29)`, 3-cycle `(7,26,30)`, and fixed point `39`. -/
def sigma40 : Equiv.Perm (Fin 40) where
  toFun := sigma40Fun
  invFun := sigma40InvFun
  left_inv := by decide
  right_inv := by decide

lemma sigma40_def : (sigma40 : Fin 40 → Fin 40) = fun x ↦
    match x.1 with
    | 0 => 16 | 16 => 10 | 10 => 22 | 22 => 4 | 4 => 24 | 24 => 37 | 37 => 6 | 6 => 18
    | 18 => 13 | 13 => 21 | 21 => 36 | 36 => 28 | 28 => 31 | 31 => 34 | 34 => 32 | 32 => 33
    | 33 => 2 | 2 => 27 | 27 => 9 | 9 => 5 | 5 => 17 | 17 => 38 | 38 => 23 | 23 => 11
    | 11 => 15 | 15 => 14 | 14 => 12 | 12 => 8 | 8 => 20 | 20 => 35 | 35 => 19 | 19 => 25
    | 25 => 1 | 1 => 3 | 3 => 29 | 29 => 0
    | 7 => 26 | 26 => 30 | 30 => 7
    | _ => x := by rfl

@[simp] lemma sigma40_apply (x : Fin 40) : sigma40 x =
    match x.1 with
    | 0 => 16 | 16 => 10 | 10 => 22 | 22 => 4 | 4 => 24 | 24 => 37 | 37 => 6 | 6 => 18
    | 18 => 13 | 13 => 21 | 21 => 36 | 36 => 28 | 28 => 31 | 31 => 34 | 34 => 32 | 32 => 33
    | 33 => 2 | 2 => 27 | 27 => 9 | 9 => 5 | 5 => 17 | 17 => 38 | 38 => 23 | 23 => 11
    | 11 => 15 | 15 => 14 | 14 => 12 | 12 => 8 | 8 => 20 | 20 => 35 | 35 => 19 | 19 => 25
    | 25 => 1 | 1 => 3 | 3 => 29 | 29 => 0
    | 7 => 26 | 26 => 30 | 30 => 7
    | _ => x := by rfl

private def checkPG33Pair (i j : ℕ) : Bool :=
  let pi := pow40At i
  let pj := pow40At j
  let sum1 := addPacked 3 32 4 pi pj
  let sum2 := addPacked 3 32 4 pi (addPacked 3 32 4 pj pj)
  let m1 := dlog40At (indexFromPack 3 32 4 sum1)
  let m2 := dlog40At (indexFromPack 3 32 4 sum2)
  if h : i < 40 ∧ j < 40 ∧ m1 < 40 ∧ m2 < 40 then
    (pow40At m1 == sum1 || negPackedAux 3 32 4 (pow40At m1) == sum1) &&
    (pow40At m2 == sum2 || negPackedAux 3 32 4 (pow40At m2) == sum2) &&
    hasNonzeroDet3 3 32
      (pow40At (sigma40Fun ⟨i, h.1⟩).1)
      (pow40At (sigma40Fun ⟨j, h.2.1⟩).1)
      (pow40At (sigma40Fun ⟨m1, h.2.2.1⟩).1) &&
    hasNonzeroDet3 3 32
      (pow40At (sigma40Fun ⟨i, h.1⟩).1)
      (pow40At (sigma40Fun ⟨j, h.2.1⟩).1)
      (pow40At (sigma40Fun ⟨m2, h.2.2.2⟩).1)
  else false

private lemma checkPG33Pair_spec {i j : ℕ} (h : checkPG33Pair i j = true) :
    let pi := pow40At i
    let pj := pow40At j
    let sum1 := addPacked 3 32 4 pi pj
    let sum2 := addPacked 3 32 4 pi (addPacked 3 32 4 pj pj)
    let m1 := dlog40At (indexFromPack 3 32 4 sum1)
    let m2 := dlog40At (indexFromPack 3 32 4 sum2)
    ∃ (hi : i < 40) (hj : j < 40) (hm1 : m1 < 40) (hm2 : m2 < 40),
      (pow40At m1 = sum1 ∨ negPackedAux 3 32 4 (pow40At m1) = sum1) ∧
      (pow40At m2 = sum2 ∨ negPackedAux 3 32 4 (pow40At m2) = sum2) ∧
      hasNonzeroDet3 3 32
        (pow40At (sigma40Fun ⟨i, hi⟩).1)
        (pow40At (sigma40Fun ⟨j, hj⟩).1)
        (pow40At (sigma40Fun ⟨m1, hm1⟩).1) = true ∧
      hasNonzeroDet3 3 32
        (pow40At (sigma40Fun ⟨i, hi⟩).1)
        (pow40At (sigma40Fun ⟨j, hj⟩).1)
        (pow40At (sigma40Fun ⟨m2, hm2⟩).1) = true := by
  dsimp only
  dsimp only [checkPG33Pair] at h
  split_ifs at h with hbounds
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨hbounds.1, hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private def checkPG33Row (i : ℕ) : Bool :=
  allPow2 40 (fun j => if i < j then checkPG33Pair i j else true) 6 0

private def checkPG33Slice (k start : ℕ) : Bool :=
  allPow2 40 checkPG33Row k start

private lemma pg33_irred : checkIrredPacked 3 32 4 32769 4 = true := by decide
private lemma pg33_pows_ok : checkPowsSeq 3 32 4 32769 40 6 pow40At = true := by decide
private lemma pg33_pow40_ok :
    mulPackedFast 3 32 4 32769 (32 ^ 6) (32 ^ 2) (pow40At 39) 32 = 2 := by decide
private lemma pg33_ord_ok :
    [(2, 4), (5, 1)].all (fun x ↦
      powPackedFast 3 32 4 32769 (32 ^ 6) (32 ^ 2) 7 32 (80 / x.1) != 1) = true := by decide

private lemma pg33_s0 : checkPG33Slice 3 0 = true := by decide
private lemma pg33_s1 : checkPG33Slice 3 8 = true := by decide
private lemma pg33_s2 : checkPG33Slice 3 16 = true := by decide
private lemma pg33_s3 : checkPG33Slice 3 24 = true := by decide
private lemma pg33_s4 : checkPG33Slice 3 32 = true := by decide
private lemma pg33_s5 : checkPG33Slice 3 40 = true := by decide
private lemma pg33_s6 : checkPG33Slice 3 48 = true := by decide
private lemma pg33_s7 : checkPG33Slice 3 56 = true := by decide

private lemma checkPG33Slice_succ (k start : ℕ)
    (h1 : checkPG33Slice k start = true) (h2 : checkPG33Slice k (start + (1 <<< k)) = true) :
    checkPG33Slice (k + 1) start = true := by
  change (if 40 ≤ start then true else
    checkPG33Slice k start && checkPG33Slice k (start + (1 <<< k))) = true
  split_ifs
  · rfl
  · simp only [Bool.and_eq_true]; exact ⟨h1, h2⟩

private lemma pg33_all_ok : checkPG33Slice 6 0 = true :=
  checkPG33Slice_succ 5 0
    (checkPG33Slice_succ 4 0 (checkPG33Slice_succ 3 0 pg33_s0 pg33_s1)
      (checkPG33Slice_succ 3 16 pg33_s2 pg33_s3))
    (checkPG33Slice_succ 4 32 (checkPG33Slice_succ 3 32 pg33_s4 pg33_s5)
      (checkPG33Slice_succ 3 48 pg33_s6 pg33_s7))

/-- **Lemma (`\label{thm:lo-pg3-f3}`, lines 407–416)**: over any finite field `F` of cardinality
`3`, there exist two distinct orthogoval $\mathrm{PG}(3, F)$ spaces on `ℙ F (Fin 4 → F)`. -/
theorem exists_pair_isOrthogoval_pg_three_f3_of_card
    {F : Type*} [Field F] [Finite F] (hF : Nat.card F = 3) :
    ∃ S₁ S₂ : ProjectiveSpaceOn F 3 (ℙ F (Fin 4 → F)), S₁ ≠ S₂ ∧ S₁.IsOrthogoval S₂ := by
  have hirr_fact : Fact (Irreducible (kroneckerModPoly 3 32 4 32769)) :=
    adjoinRoot_fact_irred (by decide) (by omega) (by decide) (by decide) pg33_irred
  let L := AdjoinRoot (kroneckerModPoly 3 32 4 32769)
  have _ : FiniteDimensional (ZMod 3) L :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis (kroneckerModPoly_monic (p := 3)).ne_zero).basis
  have _ : Finite L := Module.finite_of_finite (ZMod 3)
  let α : L := AdjoinRoot.root (kroneckerModPoly 3 32 4 32769)
  have hα0 : α ≠ 0 := adjoinRoot_root_ne_zero hirr_fact (by omega)
  have hord := adjoinRoot_orderOf_root_eq (p := 3) (base := 32) (d := 4) (R := 32769)
    (fuel := 7) hirr_fact (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    [(2, 4), (5, 1)] (by decide) (by decide) pg33_ord_ok
  have hpows : ∀ j < 40, isNormPacked 3 32 4 (pow40At j) = true ∧
      Polynomial.aeval α (polyOfPacked 3 32 4 (pow40At j)) = α ^ j :=
    checkPowsSeq_spec (p := 3) (base := 32) (d := 4) (R := 32769) (N := 40) (k := 6)
      (by omega) (by omega) (by decide) (by decide) (by decide) (by decide) (by omega)
      pg33_pows_ok
  have hpow40 : α ^ 40 = (-1 : ZMod 3) • (1 : L) := by
    have h39 := hpows 39 (by omega)
    have hmul := mulPackedFast_spec (p := 3) (base := 32) (d := 4) (R := 32769)
      (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
      h39.1 (isNormPacked_base (by omega) (by omega) (by omega))
    have ha := adjoinRoot_aeval_polyOfPacked_eq (p := 3) (base := 32) (d := 4) (R := 32769)
      (polyOfPacked 3 32 4 (pow40At 39) * polyOfPacked 3 32 4 32)
      (polyOfPacked 3 32 4 (mulPackedFast 3 32 4 32769 (32 ^ 6) (32 ^ 2) (pow40At 39) 32))
      (by rw [kroneckerModPoly_def]; exact hmul.2)
    have h2 : Polynomial.aeval α (polyOfPacked 3 32 4 2) = (-1 : ZMod 3) • (1 : L) := by
      have hpoly2 : polyOfPacked 3 32 4 2 = Polynomial.C (2 : ZMod 3) := by
        rw [polyOfPacked_eq_sum]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, limb_def]
        norm_num
      rw [hpoly2, Polynomial.aeval_C, show (2 : ZMod 3) = -1 by decide, Algebra.smul_def, mul_one]
    calc α ^ 40 = α ^ 39 * α := by ring
      _ = Polynomial.aeval α (polyOfPacked 3 32 4 (pow40At 39)) *
            Polynomial.aeval α (polyOfPacked 3 32 4 32) := by
          rw [h39.2, polyOfPacked_base (by omega) (by omega), Polynomial.aeval_X]
      _ = Polynomial.aeval α (polyOfPacked 3 32 4
            (mulPackedFast 3 32 4 32769 (32 ^ 6) (32 ^ 2) (pow40At 39) 32)) := by
          rw [← map_mul]; exact ha
      _ = (-1 : ZMod 3) • (1 : L) := by
          rw [pg33_pow40_ok]; exact h2
  have hpow_inj80 : ∀ a b : ℕ, a < 80 → b < 80 → α ^ a = α ^ b → a = b := fun a b ha hb heq ↦ by
    let u : Lˣ := Units.mk0 α hα0
    have hu : u ^ a = u ^ b := by ext; exact heq
    have hord80 : orderOf u = 80 := hord
    exact pow_eq_pow_of_lt_orderOf u (hord80 ▸ ha) (hord80 ▸ hb) hu
  let pt : Fin 40 → ℙ (ZMod 3) L :=
    fun i ↦ Projectivization.mk (ZMod 3) (α ^ i.1) (pow_ne_zero _ hα0)
  have hmk_inj : ∀ {a b : Fin 40} {s : ZMod 3}, s ≠ 0 →
      α ^ a.1 = s • α ^ b.1 → a = b := fun {a b s} hs heq ↦ by
    have hs12 : s = 1 ∨ s = 2 :=
      (by decide : ∀ t : ZMod 3, t ≠ 0 → t = 1 ∨ t = 2) s hs
    rcases hs12 with rfl | rfl
    · rw [one_smul] at heq
      exact Fin.ext (hpow_inj80 a.1 b.1 (by omega) (by omega) heq)
    · have h40 : (2 : ZMod 3) • α ^ b.1 = α ^ (40 + b.1) := by
        rw [show (2 : ZMod 3) = -1 by decide, pow_add, hpow40]
        simp [Algebra.smul_def]
      rw [h40] at heq
      have hlt : 40 + b.1 < 80 := by omega
      have ha_eq := hpow_inj80 a.1 (40 + b.1) (by omega) hlt heq
      omega
  have hinj : Function.Injective pt := by
    intro i j hij
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mp hij
    have hc0 : c ≠ 0 := fun h0 ↦ pow_ne_zero _ hα0 (by rw [← hc, h0, zero_smul])
    exact hmk_inj hc0 hc.symm
  let _ : Fintype (ℙ (ZMod 3) L) := Fintype.ofFinite _
  have hcard : Fintype.card (Fin 40) = Fintype.card (ℙ (ZMod 3) L) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank (ZMod 3) L (adjoinRoot_finrank (by omega)), Nat.card_zmod]
    norm_num [Finset.sum_range_succ]
  let e40 : Fin 40 ≃ ℙ (ZMod 3) L :=
    Equiv.ofBijective pt ((Fintype.bijective_iff_injective_and_card pt).mpr ⟨hinj, hcard⟩)
  let eV : (Fin 4 → ZMod 3) ≃ₗ[ZMod 3] L := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fin_fun, adjoinRoot_finrank (by omega)])
  let S := ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ (ZMod 3) L))
  let f : Equiv.Perm (ℙ (ZMod 3) L) := e40.permCongr sigma40
  have horth : S.IsOrthomorphism f := by
    rw [ProjectiveSpaceOn.isOrthomorphism_iff]
    intro l₁ hl₁
    rw [ProjectiveSpaceOn.isCap_iff_forall_three_not_collinear]
    rintro ⟨_, _, _, ⟨p₀, hp₀l, rfl⟩, ⟨p₁, hp₁l, rfl⟩, ⟨p₂, hp₂l, rfl⟩,
      hq₀₁, hq₀₂, hq₁₂, l₂, hl₂, hq₀m, hq₁m, hq₂m⟩
    have hp₀₁ : p₀ ≠ p₁ := fun h ↦ hq₀₁ (congrArg _ h)
    have hp₀₂ : p₀ ≠ p₂ := fun h ↦ hq₀₂ (congrArg _ h)
    have hp₁₂ : p₁ ≠ p₂ := fun h ↦ hq₁₂ (congrArg _ h)
    obtain ⟨i₀, rfl⟩ := e40.surjective p₀
    obtain ⟨i₁, rfl⟩ := e40.surjective p₁
    obtain ⟨i₂, rfl⟩ := e40.surjective p₂
    have hi₀₁ : i₀ ≠ i₁ := fun h ↦ hp₀₁ (congrArg e40 h)
    have hi₀₂ : i₀ ≠ i₂ := fun h ↦ hp₀₂ (congrArg e40 h)
    have hi₁₂ : i₁ ≠ i₂ := fun h ↦ hp₁₂ (congrArg e40 h)
    have hordered : ∃ a b c : Fin 40, a < b ∧ c ≠ a ∧ c ≠ b ∧
        (e40 a ∈ l₁ ∧ e40 b ∈ l₁ ∧ e40 c ∈ l₁) ∧
        (f (e40 a) ∈ l₂ ∧ f (e40 b) ∈ l₂ ∧ f (e40 c) ∈ l₂) := by
      rcases lt_trichotomy i₀ i₁ with hlt | heq | hgt
      · exact ⟨i₀, i₁, i₂, hlt, hi₀₂.symm, hi₁₂.symm, ⟨hp₀l, hp₁l, hp₂l⟩, ⟨hq₀m, hq₁m, hq₂m⟩⟩
      · exact absurd heq hi₀₁
      · exact ⟨i₁, i₀, i₂, hgt, hi₁₂.symm, hi₀₂.symm, ⟨hp₁l, hp₀l, hp₂l⟩, ⟨hq₁m, hq₀m, hq₂m⟩⟩
    obtain ⟨a, b, c, hab, hca, hcb, ⟨ha1, hb1, hc1⟩, ⟨ha2, hb2, hc2⟩⟩ := hordered
    have hpair_li : ∀ {x y : Fin 40}, x ≠ y →
        LinearIndependent (ZMod 3) ![α ^ x.1, α ^ y.1] := fun {x y} hxy ↦
      (Projectivization.independent_mk_iff_LinearIndependent _ _).mp
        ((Projectivization.independent_pair_iff_ne _ _).mpr (e40.injective.ne hxy))
    have hnd := not_linearIndependent_of_mem_line eV hl₁ (pow_ne_zero _ hα0) (pow_ne_zero _ hα0)
      (pow_ne_zero _ hα0) ha1 hb1 hc1
    obtain ⟨g, hgsum, idx, hgidx⟩ := Fintype.not_linearIndependent_iff.mp hnd
    rw [Fin.sum_univ_three] at hgsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hgsum
    have hg0 : g 0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, zero_add] at hgsum
      have hli := hpair_li hcb.symm
      have h0' := Fintype.linearIndependent_iff.mp hli ![g 1, g 2] (by
        simpa [Fin.sum_univ_two] using hgsum)
      fin_cases idx
      · exact hgidx h0
      · exact hgidx (h0' 0)
      · exact hgidx (h0' 1)
    have hg1 : g 1 ≠ 0 := fun h1 ↦ by
      rw [h1, zero_smul, add_zero] at hgsum
      have hli := hpair_li hca.symm
      have h0' := Fintype.linearIndependent_iff.mp hli ![g 0, g 2] (by
        simpa [Fin.sum_univ_two] using hgsum)
      fin_cases idx
      · exact hgidx (h0' 0)
      · exact hgidx h1
      · exact hgidx (h0' 1)
    have hg2 : g 2 ≠ 0 := fun h2 ↦ by
      rw [h2, zero_smul, add_zero] at hgsum
      have hli := hpair_li hab.ne
      have h0' := Fintype.linearIndependent_iff.mp hli ![g 0, g 1] (by
        simpa [Fin.sum_univ_two] using hgsum)
      fin_cases idx
      · exact hgidx (h0' 0)
      · exact hgidx (h0' 1)
      · exact hgidx h2
    let b_coef : ZMod 3 := g 1 / g 0
    let s : ZMod 3 := -(g 2 / g 0)
    have hb_ne : b_coef ≠ 0 := div_ne_zero hg1 hg0
    have hs_ne : s ≠ 0 := neg_ne_zero.mpr (div_ne_zero hg2 hg0)
    have hrel : α ^ a.1 + b_coef • α ^ b.1 = s • α ^ c.1 := by
      have hs0 := congrArg (fun x : L ↦ (g 0)⁻¹ • x) hgsum
      simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ hg0, one_smul] at hs0
      have h1 : (g 0)⁻¹ * g 1 = b_coef := by dsimp [b_coef]; ring
      have h2 : (g 0)⁻¹ * g 2 = -s := by dsimp [s]; ring
      rw [h1, h2] at hs0
      have hadd_eq : α ^ a.1 + b_coef • α ^ b.1 = -(-s • α ^ c.1) :=
        eq_neg_of_add_eq_zero_left hs0
      simpa [neg_smul] using hadd_eq
    let pi := pow40At a.1
    let pj := pow40At b.1
    let sum1 := addPacked 3 32 4 pi pj
    let sum2 := addPacked 3 32 4 pi (addPacked 3 32 4 pj pj)
    let m1 := dlog40At (indexFromPack 3 32 4 sum1)
    let m2 := dlog40At (indexFromPack 3 32 4 sum2)
    have hrow_chk : checkPG33Row a.1 = true :=
      allPow2_iff_forall (by decide : 40 ≤ 2 ^ 6) pg33_all_ok a.1 a.2
    have hpair_chk : checkPG33Pair a.1 b.1 = true := by
      have hcol := allPow2_iff_forall (by decide : 40 ≤ 2 ^ 6) hrow_chk b.1 b.2
      have hab' : a.1 < b.1 := hab
      rwa [ite_eq_left_iff.mpr fun h ↦ absurd hab' h] at hcol
    obtain ⟨hi_lt, hj_lt, hm1_lt, hm2_lt, hm1_eq, hm2_eq, hdet1, hdet2⟩ :=
      checkPG33Pair_spec hpair_chk
    have ha_sp := hpows a.1 a.2
    have hb_sp := hpows b.1 b.2
    have verify_m (sum m : ℕ) (hm_lt : m < 40)
        (hm_or : pow40At m = sum ∨ negPackedAux 3 32 4 (pow40At m) = sum)
        (hsum_ev : Polynomial.aeval α (polyOfPacked 3 32 4 sum) = s • α ^ c.1) :
        c.1 = m := by
      have hm_sp := hpows m hm_lt
      rcases hm_or with hpos | hneg
      · have hmk : α ^ m = s • α ^ c.1 := by rw [← hm_sp.2, hpos, hsum_ev]
        exact (congrArg Fin.val (@hmk_inj ⟨m, hm_lt⟩ c s hs_ne hmk)).symm
      · have hneg_sp := negPackedAux_spec (p := 3) (base := 32) (by omega) (by omega) 4 (pow40At m)
        have hmk : α ^ m = (-s) • α ^ c.1 := by
          have hev := congrArg (Polynomial.aeval α) (congrArg (polyOfPacked 3 32 4) hneg)
          rw [hneg_sp.2, map_neg, hm_sp.2, hsum_ev] at hev
          have h1 : α ^ m = - (s • α ^ c.1) := by linear_combination -hev
          simpa [neg_smul] using h1
        exact (congrArg Fin.val (@hmk_inj ⟨m, hm_lt⟩ c (-s) (neg_ne_zero.mpr hs_ne) hmk)).symm
    have hperm (x : Fin 40) : f (e40 x) = e40 (sigma40Fun x) := by
      dsimp [f]; rw [e40.symm_apply_apply]; rfl
    rw [hperm a] at ha2; rw [hperm b] at hb2; rw [hperm c] at hc2
    let a' := sigma40Fun a; let b' := sigma40Fun b; let c' := sigma40Fun c
    have ha'_sp := hpows a'.1 a'.2
    have hb'_sp := hpows b'.1 b'.2
    have hc'_sp := hpows c'.1 c'.2
    have hb12 : b_coef = 1 ∨ b_coef = 2 :=
      (by decide : ∀ t : ZMod 3, t ≠ 0 → t = 1 ∨ t = 2) b_coef hb_ne
    have hcm_det : hasNonzeroDet3 3 32 (pow40At a'.1) (pow40At b'.1) (pow40At c'.1) = true := by
      rcases hb12 with hb1 | hb2'
      · have hadd1 := addPacked_spec (p := 3) (base := 32) (d := 4) (by omega) (by omega)
          (by omega) ha_sp.1 hb_sp.1
        have hsum1_ev : Polynomial.aeval α (polyOfPacked 3 32 4 sum1) = s • α ^ c.1 := by
          change Polynomial.aeval α (polyOfPacked 3 32 4 (addPacked 3 32 4 pi pj)) = _
          rw [hadd1.2, map_add, ha_sp.2, hb_sp.2, ← one_smul (ZMod 3) (α ^ b.1), ← hb1, hrel]
        have hcm1 : c.1 = m1 := verify_m sum1 m1 hm1_lt hm1_eq hsum1_ev
        have hc_eq : c'.1 = (sigma40Fun ⟨m1, hm1_lt⟩).1 := by
          simp [c', show c = ⟨m1, hm1_lt⟩ from Fin.ext hcm1]
        rw [hc_eq]; exact hdet1
      · have haddj := addPacked_spec (p := 3) (base := 32) (d := 4) (by omega) (by omega)
          (by omega) hb_sp.1 hb_sp.1
        have hadd2 := addPacked_spec (p := 3) (base := 32) (d := 4) (by omega) (by omega)
          (by omega) ha_sp.1 haddj.1
        have hsum2_ev : Polynomial.aeval α (polyOfPacked 3 32 4 sum2) = s • α ^ c.1 := by
          change Polynomial.aeval α
            (polyOfPacked 3 32 4 (addPacked 3 32 4 pi (addPacked 3 32 4 pj pj))) = _
          rw [hadd2.2, map_add, ha_sp.2, haddj.2, map_add, hb_sp.2, ← two_smul (ZMod 3) (α ^ b.1),
            ← hb2']
          exact hrel
        have hcm2 : c.1 = m2 := verify_m sum2 m2 hm2_lt hm2_eq hsum2_ev
        have hc_eq : c'.1 = (sigma40Fun ⟨m2, hm2_lt⟩).1 := by
          simp [c', show c = ⟨m2, hm2_lt⟩ from Fin.ext hcm2]
        rw [hc_eq]; exact hdet2
    have hli := linearIndependent_of_hasNonzeroDet3 (p := 3) (base := 32) (R := 32769)
      hirr_fact.out hcm_det
    rw [ha'_sp.2, hb'_sp.2, hc'_sp.2] at hli
    exact linearIndependent_three_of_not_collinear_on_pg eV
      (pow_ne_zero _ hα0) (pow_ne_zero _ hα0) (pow_ne_zero _ hα0) hli
      ⟨l₂, hl₂, by simpa [e40, pt, a'] using ha2, by simpa [e40, pt, b'] using hb2,
        by simpa [e40, pt, c'] using hc2⟩
  have horth_space : S.IsOrthogoval (f • S) :=
    ProjectiveSpaceOn.isOrthomorphism_iff_isOrthogoval_smul.mp horth
  have hne_space : S ≠ f • S := fun heq ↦ by
    have hself := horth_space
    rw [← heq] at hself
    exact S.not_isOrthogoval_self (by omega) hself
  let φ := (Projectivization.mapEquiv eV).symm
  have hpgZ : ∃ S₁ S₂ : ProjectiveSpaceOn (ZMod 3) 3 (ℙ (ZMod 3) (Fin 4 → ZMod 3)),
      S₁ ≠ S₂ ∧ S₁.IsOrthogoval S₂ :=
    ⟨S.map φ, (f • S).map φ, fun h ↦ hne_space (ProjectiveSpaceOn.map_injective φ h),
      (ProjectiveSpaceOn.isOrthogoval_map_iff φ).mpr horth_space⟩
  obtain ⟨S₁, S₂, hne, hor⟩ := hpgZ
  let σ : ZMod 3 ≃+* F := ringEquivOfFiniteFieldCardEq (by simpa using hF.symm)
  let _ : Fintype (ℙ (ZMod 3) (Fin 4 → ZMod 3)) := Fintype.ofFinite _
  let _ : Fintype (ℙ F (Fin 4 → F)) := Fintype.ofFinite _
  have hPcard :
      Fintype.card (ℙ (ZMod 3) (Fin 4 → ZMod 3)) = Fintype.card (ℙ F (Fin 4 → F)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank (ZMod 3) (Fin 4 → ZMod 3) (Module.finrank_fin_fun (ZMod 3)),
      Projectivization.card_of_finrank F (Fin 4 → F) (Module.finrank_fin_fun F),
      Nat.card_zmod, hF]
  let eP : ℙ (ZMod 3) (Fin 4 → ZMod 3) ≃ ℙ F (Fin 4 → F) := Fintype.equivOfCardEq hPcard
  refine ⟨(ProjectiveSpaceOn.equivRingEquiv σ S₁).map eP,
    (ProjectiveSpaceOn.equivRingEquiv σ S₂).map eP, fun h ↦ hne ?_, ?_⟩
  · exact (ProjectiveSpaceOn.equivRingEquiv σ).injective (ProjectiveSpaceOn.map_injective eP h)
  · rwa [ProjectiveSpaceOn.isOrthogoval_map_iff, ProjectiveSpaceOn.isOrthogoval_equivRingEquiv_iff]

/-- `Finset` form of `exists_pair_isOrthogoval_pg_three_f3_of_card`. -/
theorem exists_finset_pair_isMutuallyOrthogoval_pg_three_f3_of_card
    {F : Type*} [Field F] [Finite F] (hF : Nat.card F = 3) :
    ∃ calS : Finset (ProjectiveSpaceOn F 3 (ℙ F (Fin 4 → F))),
      calS.card = 2 ∧
      ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn F 3 (ℙ F (Fin 4 → F)))) := by
  classical
  obtain ⟨S₁, S₂, hne, hor⟩ := exists_pair_isOrthogoval_pg_three_f3_of_card hF
  refine ⟨{S₁, S₂}, Finset.card_pair hne, ?_⟩
  rw [ProjectiveSpaceOn.isMutuallyOrthogoval_iff, Finset.coe_insert, Finset.coe_singleton,
    Set.pairwise_insert]
  simp [hor, hor.symm]

/-- Point-set transport form of `exists_pair_isOrthogoval_pg_three_f3_of_card`. -/
theorem exists_pair_isOrthogoval_pg_three_f3_on
    {F X : Type*} [Field F] [Finite F] (hF : Nat.card F = 3) (eX : ℙ F (Fin 4 → F) ≃ X) :
    ∃ S₁ S₂ : ProjectiveSpaceOn F 3 X, S₁ ≠ S₂ ∧ S₁.IsOrthogoval S₂ :=
  let ⟨S₁, S₂, hne, hor⟩ := exists_pair_isOrthogoval_pg_three_f3_of_card hF
  ⟨S₁.map eX, S₂.map eX, fun h ↦ hne (ProjectiveSpaceOn.map_injective eX h),
    (ProjectiveSpaceOn.isOrthogoval_map_iff eX).mpr hor⟩

/-- Pair of orthogoval $\mathrm{PG}(3, \mathbb{F}_3)$ spaces on `GaloisField 3 1`. -/
theorem exists_pair_isOrthogoval_pg_three_galoisField :
    ∃ S₁ S₂ : ProjectiveSpaceOn (GaloisField 3 1) 3
        (ℙ (GaloisField 3 1) (Fin 4 → GaloisField 3 1)),
      S₁ ≠ S₂ ∧ S₁.IsOrthogoval S₂ :=
  exists_pair_isOrthogoval_pg_three_f3_of_card
    (by rw [GaloisField.card 3 1 one_ne_zero, pow_one])

end Papers.arxiv_2403_12860

end
