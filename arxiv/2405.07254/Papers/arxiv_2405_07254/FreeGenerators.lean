/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2405_07254.ArrowInvariants
public import Papers.arxiv_2405_07254.SectionRestriction

/-!
# Free Generators of the Field of Quiver $U$-Invariants

This module completes the proof of the main theorem of A. N. Panov, *Equidimensional quiver
representations and their $U$-invariants* (`arXiv:2405.07254`, Section 3):

1. **Lifted Quiver Arrow Invariants (`polyPQuiver`, `polyRMinusQuiver`, `polyRPlusQuiver`)**:
   - Lifts the matrix arrow polynomials $P_{ik}(X_\alpha, X_\beta)$, $R^-_{ik}(X_\alpha, X_\beta)$,
     and $R^+_{ik}(X_\gamma, X_\alpha)$ to `QuiverPoly Q K n`, proves their $U_Q$-invariance under
     the corresponding incidence conditions (`polyPQuiver_mem_polyInvariants`,
     `polyRMinusQuiver_mem_polyInvariants`, `polyRPlusQuiver_mem_polyInvariants`), and computes
     their restrictions along $\pi : K[\mathcal{H}] \to K[\mathcal{S}]$.
2. **Triangularity on the Section Subspace (Propositions `prop-sal` and `prop-tal`)**:
   - Specializes `secVarMatrix` to anti-diagonal unit matrices to establish non-vanishing of the
     leading multipliers and triangular entry decompositions on $\mathcal{S}_\alpha$.
   - Constructs the generating system $\bigcup_{\alpha \in A}(\mathbb{P}_\alpha \sqcup
     \mathbb{D}_\alpha)$ indexed by `SectionCoord Q ψ n` (`genPolyAux`, `genPoly`) and shows
     that its restriction to $K(\mathcal{S})$ generates `SectionRatFunc Q ψ K n`.
3. **Main Theorem (`Theorem 3.7`)**:
   - Proves that over an infinite field `K`, the restriction homomorphism
     $\pi : K(\mathcal{H})^{U_Q} \to K(\mathcal{S})$ is a $K$-algebra isomorphism
     (`restrictRatEquiv`) and that $\bigcup_{\alpha \in A}(\mathbb{P}_\alpha \sqcup
     \mathbb{D}_\alpha)$ is a transcendence basis (`isTranscendenceBasis_genPoly`) freely
     generating $K(\mathcal{H})^{U_Q}$ over $K$ (`freeGeneratorsAlgEquiv`).
4. **Worked Examples & Loop-Case Boundary Witness**:
   - Formalizes Example 3.8 (a 4-vertex, 4-arrow quiver with a loop over $\mathbb{Q}$) as a concrete
     non-degenerate witness, and constructs the 1-vertex, 1-loop counterexample ($n = 2$ over
     $\mathbb{Q}$) illustrating why the loop case $\alpha = \psi(s(\alpha))$ requires non-empty
     $\mathbb{P}_{s(\alpha)} = \mathbb{P}(X_\alpha, X_\alpha)$.

## Main declarations

- `polyPQuiver`, `polyPQuiver_mem_polyInvariants`, `restrictPoly_polyPQuiver`.
- `polyRMinusQuiver`, `polyRMinusQuiver_mem_polyInvariants`, `restrictPoly_polyRMinusQuiver`.
- `polyRPlusQuiver`, `polyRPlusQuiver_mem_polyInvariants`, `restrictPoly_polyRPlusQuiver`.
- `isTriangularEntry_polyP_left`, `isTriangularEntry_polyP_right`,
  `isTriangularEntry_polyRMinus_left`, `isTriangularEntry_polyRPlus_right`.
- `IsIncidentSelection`, `genPolyAux`, `genPolyAux_mem_polyInvariants`, `genPoly`.
- `adjoin_range_restrictRat_genPoly_eq_top`, `restrictRat_surjective`, `restrictRatEquiv`,
  `isTranscendenceBasis_genPoly`, `algebraicIndependent_genPoly`, `adjoin_range_genPoly_eq_top`,
  `freeGeneratorsAlgEquiv`.
- `example38Quiver`, `example38Selection`, `example38_isIncidentSelection`,
  `example38_card_sectionCoord_two`, `loopErratumQuiver`, `loopErratumSelection`,
  `loopErratum_card_sectionCoord_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.07254`):
- Section 2, line 150 (incidence condition on $\psi : V \to A$): `IsIncidentSelection`.
- Section 3, equations `(\ref{PXY})`, `(\ref{Pb-sal})`, `(\ref{Pb-tal})`, `(\ref{Pb-alpha})`,
  lines 234–645: `polyPQuiver`, `polyRMinusQuiver`, `polyRPlusQuiver`, `genPolyAux`, `genPoly`.
- Section 3, Lemmas 3.1(1)–3.4(1) (lines 241, 340, 455, 543):
  `isTriangularEntry_polyP_left`, `isTriangularEntry_polyRMinus_left`,
  `isTriangularEntry_polyP_right`, `isTriangularEntry_polyRPlus_right`.
- Section 3, Propositions 3.3 and 3.6, lines 441–442 and
  638–639: `adjoin_range_restrictRat_genPoly_eq_top`.
- Section 3, Theorem 3.7 (`\label{main-theorem}`, lines 646–654): `restrictRatEquiv`,
  `isTranscendenceBasis_genPoly`, `algebraicIndependent_genPoly`, `adjoin_range_genPoly_eq_top`,
  `freeGeneratorsAlgEquiv`.
- Section 3, Example 3.8 (lines 656–688): `example38Quiver`, `example38Selection`,
  `example38_isIncidentSelection`, `example38_card_sectionCoord_two`.

## Formalization Notes

- In `arXiv:2405.07254v1`, Section 3, equation `(\ref{Pb-sal})` (line 437), $\mathbb{P}_{s(\alpha)}$
  is written as $\varnothing$ whenever $\alpha = \psi(s(\alpha))$. For a loop $\alpha$
  ($s(\alpha) = t(\alpha) = q$) with $\alpha = \psi(q)$, equation `(\ref{Sec-loop})` sets
  $\mathcal{S}_\alpha = \mathcal{S}^-(n)$ of dimension $n(n + 1)/2$, which has $n(n - 1)/2$ free
  coordinates below the anti-diagonal; indeed Example 3.8 (line 678) sets
  $\mathbb{P}_1 = \mathbb{P}(X_1, X_1)$ rather than $\varnothing$. `genPolyAux` uses the
  non-loop condition $s(\alpha) \ne t(\alpha) \wedge \psi(s(\alpha)) = \alpha$ matching
  `inSectionCoord` and Example 3.8; `loopErratum_card_sectionCoord_two` verifies
  $\dim K[\mathcal{S}] = 3$ for a single loop at $n = 2$.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2405_07254

/-! ### 1. Lifted Quiver Arrow Invariants and Section Restrictions -/

section LiftedArrowInvariants

private noncomputable def utMapC {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ} :
    TauCeti.upperUnitriangularGroup (Fin n) K →*
      TauCeti.upperUnitriangularGroup (Fin n) (QuiverPoly Q K n) :=
  TauCeti.UpperUnitriangularGroup.map (MvPolynomial.C : K →+* QuiverPoly Q K n)

private lemma utQuiverToGL_map_cHom {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ}
    (u : UTQuiver Q K n) (v : Q.V) :
    ((utQuiverToGL u v : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map
        (MvPolynomial.C : K →+* QuiverPoly Q K n) =
      ((utMapC (Q := Q) (K := K) (n := n) (u v) :
        TauCeti.upperUnitriangularGroup (Fin n) (QuiverPoly Q K n)) :
        GL (Fin n) (QuiverPoly Q K n)) := by
  ext i j
  simp [utMapC]

private lemma utQuiverToGL_inv_map_cHom {Q : Quiver} {K : Type*} [CommRing K] {n : ℕ}
    (u : UTQuiver Q K n) (v : Q.V) :
    (((utQuiverToGL u v)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map
        (MvPolynomial.C : K →+* QuiverPoly Q K n) =
      (((utMapC (Q := Q) (K := K) (n := n) (u v))⁻¹ :
        TauCeti.upperUnitriangularGroup (Fin n) (QuiverPoly Q K n)) :
        GL (Fin n) (QuiverPoly Q K n)) := by
  dsimp only [utMapC]
  rw [Subgroup.coe_inv, TauCeti.UpperUnitriangularGroup.coe_map]
  have hinv :
      Matrix.GeneralLinearGroup.map (MvPolynomial.C : K →+* QuiverPoly Q K n)
          ((utQuiverToGL u v)⁻¹ : GL (Fin n) K) =
        (Matrix.GeneralLinearGroup.map (MvPolynomial.C : K →+* QuiverPoly Q K n)
          (utQuiverToGL u v : GL (Fin n) K))⁻¹ :=
    map_inv (Matrix.GeneralLinearGroup.map (MvPolynomial.C : K →+* QuiverPoly Q K n)) _
  exact congrArg Units.val hinv

/-- The Case 1 / Case 3 invariant polynomial $P_{ik}(X_\alpha, X_\beta) \in K[\mathcal{H}]$
attached to arrows `α β : Q.A` and indices `i.rev < k`. -/
noncomputable def polyPQuiver (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ) (α β : Q.A)
    (i k : Fin n) (hik : i.rev < k) : QuiverPoly Q K n :=
  Matrix.polyP i k hik (varMatrix Q K n α) (varMatrix Q K n β)

/-- Definitional expansion of `polyPQuiver`. -/
theorem polyPQuiver_def (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ) (α β : Q.A)
    (i k : Fin n) (hik : i.rev < k) :
    polyPQuiver Q K n α β i k hik =
      Matrix.polyP i k hik (varMatrix Q K n α) (varMatrix Q K n β) :=
  rfl

/-- Whenever `Q.t β = Q.s α` (Case 1: $\beta$ terminates at $s(\alpha)$; or Case 3 with roles
$(\gamma, \alpha)$: $\gamma$ starts at $t(\alpha)$), `polyPQuiver Q K n α β i k hik` is a
polynomial $U_Q$-invariant. -/
theorem polyPQuiver_mem_polyInvariants (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ)
    {α β : Q.A} (hβ : Q.t β = Q.s α) (i k : Fin n) (hik : i.rev < k) :
    polyPQuiver Q K n α β i k hik ∈ polyInvariants Q K n := by
  intro u
  rw [polyPQuiver_def]
  change (polyAct (utQuiverToGL u)).toRingHom
    (Matrix.polyP i k hik (varMatrix Q K n α) (varMatrix Q K n β)) = _
  rw [Matrix.polyP_map]
  have hmap1 : (varMatrix Q K n α).map (polyAct (utQuiverToGL u)).toRingHom =
      (varMatrix Q K n α).map (polyAct (utQuiverToGL u)) := rfl
  have hmap2 : (varMatrix Q K n β).map (polyAct (utQuiverToGL u)).toRingHom =
      (varMatrix Q K n β).map (polyAct (utQuiverToGL u)) := rfl
  rw [hmap1, hmap2, varMatrix_map_polyAct, varMatrix_map_polyAct, hβ,
    utQuiverToGL_inv_map_cHom, utQuiverToGL_inv_map_cHom, utQuiverToGL_map_cHom,
    utQuiverToGL_map_cHom]
  have hinv_eq :
      ((utMapC (Q := Q) (K := K) (n := n) (u (Q.s α)) :
        TauCeti.upperUnitriangularGroup (Fin n) (QuiverPoly Q K n)) :
        GL (Fin n) (QuiverPoly Q K n)) =
      ((((utMapC (Q := Q) (K := K) (n := n) (u (Q.s α)))⁻¹)⁻¹ :
        TauCeti.upperUnitriangularGroup (Fin n) (QuiverPoly Q K n)) :
        GL (Fin n) (QuiverPoly Q K n)) := by
    rw [inv_inv]
  rw [hinv_eq]
  exact Matrix.polyP_conj_upperUnitriangularGroup
    (utMapC (u (Q.t α)))⁻¹ (utMapC (u (Q.s α)))⁻¹ (utMapC (u (Q.s β)))⁻¹ i k hik _ _

/-- Restriction of `polyPQuiver` to `SectionPoly Q ψ K n`. -/
theorem restrictPoly_polyPQuiver (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [CommRing K] (n : ℕ)
    (α β : Q.A) (i k : Fin n) (hik : i.rev < k) :
    restrictPoly Q ψ K n (polyPQuiver Q K n α β i k hik) =
      Matrix.polyP i k hik (secVarMatrix Q ψ K n α) (secVarMatrix Q ψ K n β) := by
  rw [polyPQuiver_def]
  change (restrictPoly Q ψ K n).toRingHom
    (Matrix.polyP i k hik (varMatrix Q K n α) (varMatrix Q K n β)) = _
  rw [Matrix.polyP_map]
  have hmap1 : (varMatrix Q K n α).map (restrictPoly Q ψ K n).toRingHom =
      (varMatrix Q K n α).map (restrictPoly Q ψ K n) := rfl
  have hmap2 : (varMatrix Q K n β).map (restrictPoly Q ψ K n).toRingHom =
      (varMatrix Q K n β).map (restrictPoly Q ψ K n) := rfl
  rw [hmap1, hmap2, restrictPoly_varMatrix, restrictPoly_varMatrix]

/-- The Case 2 invariant polynomial $R^-_{ik}(X_\alpha, X_\beta) \in K[\mathcal{H}]$ attached to
arrows `α β : Q.A` and indices `i.rev < k`. -/
noncomputable def polyRMinusQuiver (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ) (α β : Q.A)
    (i k : Fin n) (hik : i.rev < k) : QuiverPoly Q K n :=
  Matrix.polyRMinus i k hik (varMatrix Q K n α) (varMatrix Q K n β)

/-- Definitional expansion of `polyRMinusQuiver`. -/
theorem polyRMinusQuiver_def (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ) (α β : Q.A)
    (i k : Fin n) (hik : i.rev < k) :
    polyRMinusQuiver Q K n α β i k hik =
      Matrix.polyRMinus i k hik (varMatrix Q K n α) (varMatrix Q K n β) :=
  rfl

/-- Whenever `Q.s β = Q.s α` (Case 2: $\beta$ starts at $s(\alpha)$),
`polyRMinusQuiver Q K n α β i k hik` is a polynomial $U_Q$-invariant. -/
theorem polyRMinusQuiver_mem_polyInvariants (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ)
    {α β : Q.A} (hβ : Q.s β = Q.s α) (i k : Fin n) (hik : i.rev < k) :
    polyRMinusQuiver Q K n α β i k hik ∈ polyInvariants Q K n := by
  intro u
  rw [polyRMinusQuiver_def]
  change (polyAct (utQuiverToGL u)).toRingHom
    (Matrix.polyRMinus i k hik (varMatrix Q K n α) (varMatrix Q K n β)) = _
  rw [Matrix.polyRMinus_map]
  have hmap1 : (varMatrix Q K n α).map (polyAct (utQuiverToGL u)).toRingHom =
      (varMatrix Q K n α).map (polyAct (utQuiverToGL u)) := rfl
  have hmap2 : (varMatrix Q K n β).map (polyAct (utQuiverToGL u)).toRingHom =
      (varMatrix Q K n β).map (polyAct (utQuiverToGL u)) := rfl
  rw [hmap1, hmap2, varMatrix_map_polyAct, varMatrix_map_polyAct, hβ,
    utQuiverToGL_inv_map_cHom, utQuiverToGL_inv_map_cHom, utQuiverToGL_map_cHom]
  exact Matrix.polyRMinus_conj_upperUnitriangularGroup
    (utMapC (u (Q.t α)))⁻¹ (utMapC (u (Q.s α)))⁻¹ (utMapC (u (Q.t β)))⁻¹ i k hik _ _

/-- Restriction of `polyRMinusQuiver` to `SectionPoly Q ψ K n`. -/
theorem restrictPoly_polyRMinusQuiver (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [CommRing K]
    (n : ℕ) (α β : Q.A) (i k : Fin n) (hik : i.rev < k) :
    restrictPoly Q ψ K n (polyRMinusQuiver Q K n α β i k hik) =
      Matrix.polyRMinus i k hik (secVarMatrix Q ψ K n α) (secVarMatrix Q ψ K n β) := by
  rw [polyRMinusQuiver_def]
  change (restrictPoly Q ψ K n).toRingHom
    (Matrix.polyRMinus i k hik (varMatrix Q K n α) (varMatrix Q K n β)) = _
  rw [Matrix.polyRMinus_map]
  have hmap1 : (varMatrix Q K n α).map (restrictPoly Q ψ K n).toRingHom =
      (varMatrix Q K n α).map (restrictPoly Q ψ K n) := rfl
  have hmap2 : (varMatrix Q K n β).map (restrictPoly Q ψ K n).toRingHom =
      (varMatrix Q K n β).map (restrictPoly Q ψ K n) := rfl
  rw [hmap1, hmap2, restrictPoly_varMatrix, restrictPoly_varMatrix]

/-- The Case 4 invariant polynomial $R^+_{ik}(X_\gamma, X_\alpha) \in K[\mathcal{H}]$ attached to
arrows `γ α : Q.A` and indices `k < i.rev`. -/
noncomputable def polyRPlusQuiver (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ) (γ α : Q.A)
    (i k : Fin n) (hik : k < i.rev) : QuiverPoly Q K n :=
  Matrix.polyRPlus i k hik (varMatrix Q K n γ) (varMatrix Q K n α)

/-- Definitional expansion of `polyRPlusQuiver`. -/
theorem polyRPlusQuiver_def (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ) (γ α : Q.A)
    (i k : Fin n) (hik : k < i.rev) :
    polyRPlusQuiver Q K n γ α i k hik =
      Matrix.polyRPlus i k hik (varMatrix Q K n γ) (varMatrix Q K n α) :=
  rfl

/-- Whenever `Q.t γ = Q.t α` (Case 4: $\gamma$ terminates at $t(\alpha)$),
`polyRPlusQuiver Q K n γ α i k hik` is a polynomial $U_Q$-invariant. -/
theorem polyRPlusQuiver_mem_polyInvariants (Q : Quiver) (K : Type*) [CommRing K] (n : ℕ)
    {γ α : Q.A} (hγ : Q.t γ = Q.t α) (i k : Fin n) (hik : k < i.rev) :
    polyRPlusQuiver Q K n γ α i k hik ∈ polyInvariants Q K n := by
  intro u
  rw [polyRPlusQuiver_def]
  change (polyAct (utQuiverToGL u)).toRingHom
    (Matrix.polyRPlus i k hik (varMatrix Q K n γ) (varMatrix Q K n α)) = _
  rw [Matrix.polyRPlus_map]
  have hmap1 : (varMatrix Q K n γ).map (polyAct (utQuiverToGL u)).toRingHom =
      (varMatrix Q K n γ).map (polyAct (utQuiverToGL u)) := rfl
  have hmap2 : (varMatrix Q K n α).map (polyAct (utQuiverToGL u)).toRingHom =
      (varMatrix Q K n α).map (polyAct (utQuiverToGL u)) := rfl
  rw [hmap1, hmap2, varMatrix_map_polyAct, varMatrix_map_polyAct, hγ,
    utQuiverToGL_inv_map_cHom, utQuiverToGL_map_cHom, utQuiverToGL_map_cHom]
  exact Matrix.polyRPlus_conj_upperUnitriangularGroup
    (utMapC (u (Q.t α)))⁻¹ (utMapC (u (Q.s α)))⁻¹ (utMapC (u (Q.s γ)))⁻¹ i k hik _ _

/-- Restriction of `polyRPlusQuiver` to `SectionPoly Q ψ K n`. -/
theorem restrictPoly_polyRPlusQuiver (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [CommRing K]
    (n : ℕ) (γ α : Q.A) (i k : Fin n) (hik : k < i.rev) :
    restrictPoly Q ψ K n (polyRPlusQuiver Q K n γ α i k hik) =
      Matrix.polyRPlus i k hik (secVarMatrix Q ψ K n γ) (secVarMatrix Q ψ K n α) := by
  rw [polyRPlusQuiver_def]
  change (restrictPoly Q ψ K n).toRingHom
    (Matrix.polyRPlus i k hik (varMatrix Q K n γ) (varMatrix Q K n α)) = _
  rw [Matrix.polyRPlus_map]
  have hmap1 : (varMatrix Q K n γ).map (restrictPoly Q ψ K n).toRingHom =
      (varMatrix Q K n γ).map (restrictPoly Q ψ K n) := rfl
  have hmap2 : (varMatrix Q K n α).map (restrictPoly Q ψ K n).toRingHom =
      (varMatrix Q K n α).map (restrictPoly Q ψ K n) := rfl
  rw [hmap1, hmap2, restrictPoly_varMatrix, restrictPoly_varMatrix]

private lemma det_mem_range_aeval_prec_of_entry {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {n m : ℕ} (M : Matrix (Fin n) (Fin n) A) (p : Fin n × Fin n)
    (B : Matrix (Fin m) (Fin m) A)
    (hB : ∀ r c : Fin m,
      (∃ s : F, B r c = algebraMap F A s) ∨
        ∃ q : Fin n × Fin n, Matrix.EntryPrec q p ∧ B r c = M q.1 q.2) :
    ∃ P : MvPolynomial {q : Fin n × Fin n // Matrix.EntryPrec q p} F,
      MvPolynomial.aeval (fun q ↦ M q.1.1 q.1.2) P = B.det := by
  classical
  have hentry : ∀ r c : Fin m,
      ∃ P : MvPolynomial {q : Fin n × Fin n // Matrix.EntryPrec q p} F,
        MvPolynomial.aeval (fun q ↦ M q.1.1 q.1.2) P = B r c := by
    intro r c
    rcases hB r c with ⟨s, hs⟩ | ⟨q, hqp, hq⟩
    · exact ⟨MvPolynomial.C s, by simp [hs]⟩
    · exact ⟨MvPolynomial.X ⟨q, hqp⟩, by simp [hq]⟩
  choose P hP using hentry
  let Pmat : Matrix (Fin m) (Fin m)
      (MvPolynomial {q : Fin n × Fin n // Matrix.EntryPrec q p} F) := P
  refine ⟨Pmat.det, ?_⟩
  let φ : MvPolynomial {q : Fin n × Fin n // Matrix.EntryPrec q p} F →+* A :=
    (MvPolynomial.aeval (fun q ↦ M q.1.1 q.1.2)).toRingHom
  have hmap : φ.mapMatrix Pmat = B := by
    ext r c
    exact hP r c
  change φ Pmat.det = B.det
  rw [RingHom.map_det, hmap]

private lemma isTriangularEntry_of_submatrix_topRight_general {F A : Type*} [Field F] [CommRing A]
    [Algebra F A] {n m : ℕ} (M : Matrix (Fin n) (Fin n) A) (p : Fin n × Fin n)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) A)
    (htop : B 0 (Fin.last m) = M p.1 p.2)
    (hrest : ∀ (r c : Fin (m + 1)), (r, c) ≠ (0, Fin.last m) →
      (∃ s : F, B r c = algebraMap F A s) ∨
        ∃ q : Fin n × Fin n, Matrix.EntryPrec q p ∧ B r c = M q.1 q.2)
    (hcof : (B.submatrix (0 : Fin (m + 1)).succAbove (Fin.last m).succAbove).det ≠ 0) :
    Matrix.IsTriangularEntry F M p B.det := by
  classical
  let r₀ : Fin (m + 1) := 0
  let c₀ : Fin (m + 1) := Fin.last m
  let B₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) A :=
    Matrix.of fun r c ↦ if r = r₀ ∧ c = c₀ then 0 else B r c
  let Cof : Matrix (Fin m) (Fin m) A := B.submatrix r₀.succAbove c₀.succAbove
  obtain ⟨S₀, hS₀⟩ := det_mem_range_aeval_prec_of_entry (F := F) M p Cof fun r c ↦
    hrest (r₀.succAbove r) (c₀.succAbove c) fun heq ↦
      r₀.succAbove_ne r (Prod.mk.inj heq).1
  obtain ⟨R, hR⟩ := det_mem_range_aeval_prec_of_entry (F := F) M p B₀ fun r c ↦ by
    by_cases hrc : r = r₀ ∧ c = c₀
    · left; exact ⟨0, by simp [B₀, hrc]⟩
    · simpa [B₀, hrc] using hrest r c fun heq ↦ hrc (Prod.mk.inj heq)
  let signF : F := (-1 : F) ^ (r₀.1 + c₀.1)
  have hsign_ne : signF ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  refine ⟨MvPolynomial.C signF * S₀, R, ?_, ?_⟩
  · rw [map_mul, MvPolynomial.aeval_C, hS₀]
    intro hmul
    apply hcof
    have hinv := congrArg (fun x ↦ algebraMap F A signF⁻¹ * x) hmul
    rw [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hsign_ne, map_one, one_mul] at hinv
    exact hinv
  · rw [Matrix.det_eq_cofactor_add_zeroEntry B r₀ c₀, htop, map_mul, MvPolynomial.aeval_C,
      hS₀, hR]
    have hsign_eq : algebraMap F A signF = (-1 : A) ^ (r₀.1 + c₀.1) := by simp [signF]
    rw [hsign_eq]
    ring

/-- **Lemma 3.1(1)**: for `i.rev < k`, $P_{ik}(X, Y)$ is obtained by a
triangular transformation from $x_{ik}$ over any base field `F` containing the entries of `Y`,
provided $D_k(Y) \ne 0$ and $D_m(X) \ne 0$ for all `i < m`. -/
theorem isTriangularEntry_polyP_left {F A : Type*} [Field F] [CommRing A] [Nontrivial A]
    [Algebra F A] {n : ℕ} (X : Matrix (Fin n) (Fin n) A) (Y : Matrix (Fin n) (Fin n) F)
    (i k : Fin n) (hik : i.rev < k)
    (hDX : ∀ m : Fin n, i < m → Matrix.lowerLeftMinor m X ≠ 0)
    (hDY : Matrix.lowerLeftMinor k Y ≠ 0) :
    Matrix.IsTriangularEntry F X (i, k)
      (Matrix.polyP i k hik X (Y.map (algebraMap F A))) := by
  classical
  have hlead : Matrix.IsTriangularEntry F X (i, k)
      (Matrix.minorN k k le_rfl Y • Matrix.minorM i k hik.le X) := by
    rw [Matrix.minorN_self]
    exact (Matrix.isTriangularEntry_minorM X i k hik.le hDX).smul_of_ne_zero hDY
  obtain ⟨S, R₀, hS0, hlead_eq⟩ := hlead
  have hterm : ∀ j : Fin n,
      ∃ P : MvPolynomial {q : Fin n × Fin n // Matrix.EntryPrec q (i, k)} F,
        MvPolynomial.aeval (fun q ↦ X q.1.1 q.1.2) P =
          if h : j ≠ k ∧ i.rev ≤ j ∧ j ≤ k then
            Matrix.minorM i j h.2.1 X * Matrix.minorN j k h.2.2 (Y.map (algebraMap F A))
          else 0 := by
    intro j
    by_cases h : j ≠ k ∧ i.rev ≤ j ∧ j ≤ k
    · rw [dite_eq_left h, ← Matrix.minorN_map (algebraMap F A)]
      have hjlt : j.1 < k.1 := lt_of_le_of_ne h.2.2 (Fin.val_ne_of_ne h.1)
      obtain ⟨Pj, hPj⟩ := det_mem_range_aeval_prec_of_entry (F := F) X (i, k)
        (Matrix.submatrixM i j h.2.1 X) fun r c ↦ by
          right
          refine ⟨(⟨i.1 + r.1, by omega⟩, if c.1 < i.rev.1 then ⟨c.1, by omega⟩ else j), ?_, rfl⟩
          rw [Matrix.entryPrec_iff]
          left
          split_ifs with hc
          · have hlt : i.rev.1 < k.1 := hik
            simp only [Fin.lt_def]
            omega
          · exact hjlt
      refine ⟨MvPolynomial.C (Matrix.minorN j k h.2.2 Y) * Pj, ?_⟩
      rw [map_mul, MvPolynomial.aeval_C, hPj, ← Matrix.minorM_def, mul_comm]
    · exact ⟨0, by rw [dite_eq_right h, map_zero]⟩
  choose Pj hPj using hterm
  refine ⟨S, R₀ + ∑ j ∈ Finset.univ.erase k, Pj j, hS0, ?_⟩
  rw [Matrix.polyP_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    dite_eq_left ⟨hik.le, le_rfl⟩, ← Matrix.minorN_map (algebraMap F A),
    mul_comm (Matrix.minorM _ _ _ _), ← Algebra.smul_def, hlead_eq, map_add, map_sum]
  have hsum : (∑ j ∈ Finset.univ.erase k, MvPolynomial.aeval (fun q ↦ X q.1.1 q.1.2) (Pj j)) =
      ∑ j ∈ Finset.univ.erase k,
        if h : i.rev ≤ j ∧ j ≤ k then
          Matrix.minorM i j h.1 X * Matrix.minorN j k h.2 (Y.map (algebraMap F A))
        else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    rw [hPj j]
    by_cases h : i.rev ≤ j ∧ j ≤ k
    · rw [dite_eq_left ⟨hjk, h⟩, dite_eq_left h]
    · rw [dite_eq_right (fun h' ↦ h h'.2), dite_eq_right h]
  rw [hsum]
  ring

/-- **Lemma 3.3(1)**: for `i.rev < k`, $P_{ik}(Z, X)$ is obtained by a
triangular transformation from $x_{i', k'}$ over any base field `F` containing the entries of `Z`,
provided $D_i(Z) \ne 0$ and $D_m(X) \ne 0$ for all `k < m`. -/
theorem isTriangularEntry_polyP_right {F A : Type*} [Field F] [CommRing A] [Nontrivial A]
    [Algebra F A] {n : ℕ} (Z : Matrix (Fin n) (Fin n) F) (X : Matrix (Fin n) (Fin n) A)
    (i k : Fin n) (hik : i.rev < k)
    (hDZ : Matrix.lowerLeftMinor i Z ≠ 0)
    (hDX : ∀ m : Fin n, k < m → Matrix.lowerLeftMinor m X ≠ 0) :
    Matrix.IsTriangularEntry F X (i.rev, k.rev)
      (Matrix.polyP i k hik (Z.map (algebraMap F A)) X) := by
  classical
  have hlead : Matrix.IsTriangularEntry F X (i.rev, k.rev)
      (Matrix.minorM i i.rev le_rfl Z • Matrix.minorN i.rev k hik.le X) := by
    rw [Matrix.minorM_self]
    exact (Matrix.isTriangularEntry_minorN X i.rev k hik.le hDX).smul_of_ne_zero hDZ
  obtain ⟨S, R₀, hS0, hlead_eq⟩ := hlead
  have hterm : ∀ j : Fin n,
      ∃ P : MvPolynomial {q : Fin n × Fin n // Matrix.EntryPrec q (i.rev, k.rev)} F,
        MvPolynomial.aeval (fun q ↦ X q.1.1 q.1.2) P =
          if h : j ≠ i.rev ∧ i.rev ≤ j ∧ j ≤ k then
            Matrix.minorM i j h.2.1 (Z.map (algebraMap F A)) * Matrix.minorN j k h.2.2 X
          else 0 := by
    intro j
    by_cases h : j ≠ i.rev ∧ i.rev ≤ j ∧ j ≤ k
    · rw [dite_eq_left h, ← Matrix.minorM_map (algebraMap F A)]
      have hilt : i.rev < j := lt_of_le_of_ne h.2.1 h.1.symm
      obtain ⟨Pj, hPj⟩ := det_mem_range_aeval_prec_of_entry (F := F) X (i.rev, k.rev)
        (Matrix.submatrixN j k h.2.2 X) fun r c ↦ by
          right
          refine ⟨(if r.1 = 0 then j else ⟨k.1 + r.1, by omega⟩, ⟨c.1, by omega⟩), ?_, rfl⟩
          rw [Matrix.entryPrec_iff]
          by_cases hc : c.1 < k.rev.1
          · left
            exact hc
          · right
            have hce : (⟨c.1, by omega⟩ : Fin n) = k.rev := by
              ext
              have hc' : c.1 < n - k.1 := c.isLt
              simp only [Fin.val_rev] at hc ⊢
              omega
            refine ⟨hce, ?_⟩
            split_ifs with hr0
            · exact hilt
            · refine hilt.trans_le (h.2.2.trans ?_)
              simp only [Fin.le_def]
              have hrpos : 0 < r.1 := Nat.pos_of_ne_zero hr0
              omega
      refine ⟨MvPolynomial.C (Matrix.minorM i j h.2.1 Z) * Pj, ?_⟩
      rw [map_mul, MvPolynomial.aeval_C, hPj, ← Matrix.minorN_def]
    · exact ⟨0, by rw [dite_eq_right h, map_zero]⟩
  choose Pj hPj using hterm
  refine ⟨S, R₀ + ∑ j ∈ Finset.univ.erase i.rev, Pj j, hS0, ?_⟩
  rw [Matrix.polyP_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i.rev),
    dite_eq_left ⟨le_rfl, hik.le⟩, ← Matrix.minorM_map (algebraMap F A), ← Algebra.smul_def,
    hlead_eq, map_add, map_sum]
  have hsum : (∑ j ∈ Finset.univ.erase i.rev, MvPolynomial.aeval (fun q ↦ X q.1.1 q.1.2) (Pj j)) =
      ∑ j ∈ Finset.univ.erase i.rev,
        if h : i.rev ≤ j ∧ j ≤ k then
          Matrix.minorM i j h.1 (Z.map (algebraMap F A)) * Matrix.minorN j k h.2 X
        else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i.rev := (Finset.mem_erase.mp hj).1
    rw [hPj j]
    by_cases h : i.rev ≤ j ∧ j ≤ k
    · rw [dite_eq_left ⟨hji, h⟩, dite_eq_left h]
    · rw [dite_eq_right (fun h' ↦ h h'.2), dite_eq_right h]
  rw [hsum]
  ring

/-- **Lemma 3.2(1)**: for `i.rev < k`, $R^-_{ik}(X, Y)$ is obtained by a
triangular transformation from $x_{ik}$ over any base field `F` containing the entries of `Y`,
whenever the top-right `(0, k)` cofactor of `submatrixRMinus i k hik X (Y.map (algebraMap F A))`
is nonzero. -/
theorem isTriangularEntry_polyRMinus_left {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {n : ℕ} (X : Matrix (Fin n) (Fin n) A) (Y : Matrix (Fin n) (Fin n) F)
    (i k : Fin n) (hik : i.rev < k)
    (hcof : ((Matrix.submatrixRMinus i k hik X (Y.map (algebraMap F A))).submatrix
      (0 : Fin (k.1 + 1)).succAbove (Fin.last k.1).succAbove).det ≠ 0) :
    Matrix.IsTriangularEntry F X (i, k)
      (Matrix.polyRMinus i k hik X (Y.map (algebraMap F A))) := by
  have hi : i.1 < n := i.isLt
  have hk : k.1 < n := k.isLt
  rw [Matrix.polyRMinus_def]
  refine isTriangularEntry_of_submatrix_topRight_general (F := F) X (i, k) _ ?_ ?_ hcof
  · rw [Matrix.submatrixRMinus_def]
    dsimp only
    have h0 : (0 : Fin (k.1 + 1)).1 < n - i.1 := Nat.sub_pos_of_lt hi
    rw [dite_eq_left h0]
    refine congrArg₂ X (by ext; simp) (by ext; simp)
  · intro r c hne
    by_cases hr : r.1 < n - i.1
    · right
      refine ⟨(⟨i.1 + r.1, by omega⟩, ⟨c.1, by omega⟩), ?_, ?_⟩
      · rw [Matrix.entryPrec_iff]
        by_cases hc : c = Fin.last k.1
        · right
          have hr0 : r ≠ 0 := fun hr0 ↦ hne (Prod.ext hr0 hc)
          have hrpos : 0 < r.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hr0)
          refine ⟨by ext; simp [hc], ?_⟩
          simp only [Fin.lt_def]
          omega
        · left
          have hclt : c.1 < k.1 := Nat.lt_of_le_of_ne (Fin.le_last c) (Fin.val_ne_of_ne hc)
          exact hclt
      · simp [Matrix.submatrixRMinus_def, hr]
    · left
      exact ⟨Y ⟨n - (k.1 + 1) + r.1, by omega⟩ ⟨c.1, by omega⟩,
        by simp [Matrix.submatrixRMinus_def, hr]⟩

/-- **Lemma 3.4(1)**: for `k < i.rev`, $R^+_{ik}(Z, X)$ is obtained by a
triangular transformation from $x_{ik}$ over any base field `F` containing the entries of `Z`,
whenever the top-right `(0, n - 1 - i)` cofactor of
`submatrixRPlus i k hik (Z.map (algebraMap F A)) X` is nonzero. -/
theorem isTriangularEntry_polyRPlus_right {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {n : ℕ} (Z : Matrix (Fin n) (Fin n) F) (X : Matrix (Fin n) (Fin n) A)
    (i k : Fin n) (hik : k < i.rev)
    (hcof : ((Matrix.submatrixRPlus i k hik (Z.map (algebraMap F A)) X).submatrix
      (fun r : Fin (n - 1 - i.1) ↦ (⟨r.1 + 1, by omega⟩ : Fin (n - i.1)))
      (fun c : Fin (n - 1 - i.1) ↦ (⟨c.1, by omega⟩ : Fin (n - i.1)))).det ≠ 0) :
    Matrix.IsTriangularEntry F X (i, k)
      (Matrix.polyRPlus i k hik (Z.map (algebraMap F A)) X) := by
  have hi : i.1 < n := i.isLt
  have hlt : k.1 < i.rev.1 := hik
  simp only [Fin.val_rev] at hlt
  have hlen : n - i.1 = (n - 1 - i.1) + 1 := by omega
  let e : Fin ((n - 1 - i.1) + 1) ≃ Fin (n - i.1) := finCongr hlen.symm
  let B : Matrix (Fin ((n - 1 - i.1) + 1)) (Fin ((n - 1 - i.1) + 1)) A :=
    (Matrix.submatrixRPlus i k hik (Z.map (algebraMap F A)) X).submatrix e e
  rw [Matrix.polyRPlus_def, ← Matrix.det_submatrix_equiv_self e]
  refine isTriangularEntry_of_submatrix_topRight_general (F := F) X (i, k) B ?_ ?_ ?_
  · have hnot : ¬ (e (Fin.last (n - 1 - i.1))).1 < i.rev.1 - k.1 := by
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_last, Fin.val_rev]
      omega
    dsimp only [B]
    rw [Matrix.submatrix_apply, Matrix.submatrixRPlus_def]
    dsimp only
    rw [dite_eq_right hnot]
    refine congrArg₂ X (by ext; simp [e]) (by ext; simp [e, Fin.val_last, Fin.val_rev]; omega)
  · intro r c hne
    dsimp only [B]
    rw [Matrix.submatrix_apply, Matrix.submatrixRPlus_def]
    dsimp only
    by_cases hc : (e c).1 < i.rev.1 - k.1
    · left
      rw [dite_eq_left hc]
      exact ⟨Z ⟨i.1 + (e r).1, by omega⟩ ⟨(e c).1, by omega⟩, rfl⟩
    · right
      rw [dite_eq_right hc]
      refine ⟨(⟨i.1 + (e r).1, by omega⟩, ⟨(e c).1 - (i.rev.1 - k.1), by omega⟩), ?_, rfl⟩
      rw [Matrix.entryPrec_iff]
      by_cases hclast : c = Fin.last (n - 1 - i.1)
      · right
        have hr0 : r ≠ 0 := fun hr0 ↦ hne (Prod.ext hr0 hclast)
        have hrpos : 0 < r.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hr0)
        refine ⟨by ext; simp [hclast, e, Fin.val_rev]; omega, ?_⟩
        simp only [Fin.lt_def, e, finCongr_apply, Fin.val_cast]
        omega
      · left
        have hclt : c.1 < n - 1 - i.1 :=
          Nat.lt_of_le_of_ne (Fin.le_last c) (Fin.val_ne_of_ne hclast)
        simp only [Fin.val_rev, e, finCongr_apply, Fin.val_cast] at hc
        simp only [Fin.lt_def, e, finCongr_apply, Fin.val_cast, Fin.val_rev]
        omega
  · have hsub : B.submatrix (0 : Fin ((n - 1 - i.1) + 1)).succAbove
        (Fin.last (n - 1 - i.1)).succAbove =
        (Matrix.submatrixRPlus i k hik (Z.map (algebraMap F A)) X).submatrix
          (fun r : Fin (n - 1 - i.1) ↦ (⟨r.1 + 1, by omega⟩ : Fin (n - i.1)))
          (fun c : Fin (n - 1 - i.1) ↦ (⟨c.1, by omega⟩ : Fin (n - i.1))) := by
      ext r c
      dsimp only [B]
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last]
      refine congrArg₂ (Matrix.submatrixRPlus i k hik (Z.map (algebraMap F A)) X)
        (by ext; simp [e]) (by ext; simp [e])
    rw [hsub]
    exact hcof

end LiftedArrowInvariants

/-! ### 2. Section Matrix Specializations and Anti-Triangular Properties -/

section SectionMatrixProperties

/-- When `ψ (Q.t α) = α`, `secVarMatrix Q ψ K n α` is lower anti-triangular ($\mathcal{S}^-(n)$).
-/
theorem secVarMatrix_isLowerAntiTriangular_of_eq_target (Q : Quiver) (ψ : Q.V → Q.A)
    (K : Type*) [CommRing K] (n : ℕ) {α : Q.A} (ht : ψ (Q.t α) = α) :
    Matrix.IsLowerAntiTriangular (secVarMatrix Q ψ K n α) := by
  intro i j hij
  refine secVarMatrix_apply_of_not_inSectionCoord Q ψ K α ?_
  intro hc
  exact not_le_of_gt hij (hc.1 ht)

/-- When `Q.s α ≠ Q.t α` and `ψ (Q.s α) = α`, `secVarMatrix Q ψ K n α` is upper anti-triangular
($\mathcal{S}^+(n)$). -/
theorem secVarMatrix_isUpperAntiTriangular_of_eq_source_ne_target (Q : Quiver) (ψ : Q.V → Q.A)
    (K : Type*) [CommRing K] (n : ℕ) {α : Q.A} (hne : Q.s α ≠ Q.t α) (hs : ψ (Q.s α) = α) :
    Matrix.IsUpperAntiTriangular (secVarMatrix Q ψ K n α) := by
  intro i j hij
  refine secVarMatrix_apply_of_not_inSectionCoord Q ψ K α ?_
  intro hc
  exact not_le_of_gt hij (hc.2 ⟨hne, hs⟩)

private noncomputable def evalAntiDiagOne (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [Field K]
    (n : ℕ) : SectionPoly Q ψ K n →ₐ[K] K :=
  MvPolynomial.aeval fun c ↦ if c.2.1.2 = c.2.1.1.rev then (1 : K) else 0

private lemma secVarMatrix_map_evalAntiDiagOne (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [Field K]
    (n : ℕ) (α : Q.A) :
    (secVarMatrix Q ψ K n α).map (evalAntiDiagOne Q ψ K n) = Matrix.antiDiagOne K n := by
  ext i j
  simp only [Matrix.map_apply, Matrix.antiDiagOne_apply]
  by_cases hij : j = i.rev
  · subst hij
    rw [secVarMatrix_apply_of_inSectionCoord Q ψ K α (inSectionCoord_antiDiag Q ψ α i),
      evalAntiDiagOne, MvPolynomial.aeval_X, ite_eq_left rfl]
  · rw [ite_eq_right hij]
    by_cases hc : inSectionCoord Q ψ α (i, j)
    · rw [secVarMatrix_apply_of_inSectionCoord Q ψ K α hc, evalAntiDiagOne, MvPolynomial.aeval_X,
        ite_eq_right hij]
    · rw [secVarMatrix_apply_of_not_inSectionCoord Q ψ K α hc, map_zero]

private lemma lowerLeftMinor_secVarMatrix_ne_zero (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*)
    [Field K] (n : ℕ) (α : Q.A) (m : Fin n) :
    Matrix.lowerLeftMinor m (secVarMatrix Q ψ K n α) ≠ 0 := by
  intro h0
  have hev := congrArg (evalAntiDiagOne Q ψ K n) h0
  rw [map_zero] at hev
  change (evalAntiDiagOne Q ψ K n).toRingHom
    (Matrix.lowerLeftMinor m (secVarMatrix Q ψ K n α)) = 0 at hev
  rw [Matrix.lowerLeftMinor_map] at hev
  have hmap :
      (secVarMatrix Q ψ K n α).map (evalAntiDiagOne Q ψ K n).toRingHom =
        (secVarMatrix Q ψ K n α).map (evalAntiDiagOne Q ψ K n) := rfl
  rw [hmap, secVarMatrix_map_evalAntiDiagOne] at hev
  exact Matrix.lowerLeftMinor_antiDiagOne_ne_zero K m hev

private noncomputable def evalAntiDiagBlock (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [Field K]
    (n : ℕ) (α : Q.A) (diagSum rowMin : ℕ) : SectionPoly Q ψ K n →ₐ[K] K := by
  classical
  exact MvPolynomial.aeval fun c ↦
    if c.1 = α ∧ c.2.1.1.1 + c.2.1.2.1 = diagSum ∧ rowMin ≤ c.2.1.1.1 then (1 : K) else 0

private lemma exists_eval_submatrixBlockM_eq_antiDiagOne (Q : Quiver) (ψ : Q.V → Q.A)
    (K : Type*) [Field K] {n : ℕ} (α : Q.A) (i k : Fin n) (hik : i.rev < k)
    (hbelow : ¬ (Q.s α ≠ Q.t α ∧ ψ (Q.s α) = α)) :
    ∃ ev : SectionPoly Q ψ K n →ₐ[K] K,
      (Matrix.submatrixBlockM i k hik (secVarMatrix Q ψ K n α)).map ev =
        Matrix.antiDiagOne K (n - i.1) := by
  refine ⟨evalAntiDiagBlock Q ψ K n α (i.1 + k.1) i.1, ?_⟩
  ext r c
  simp only [Matrix.map_apply, Matrix.submatrixBlockM_apply, Matrix.antiDiagOne_apply]
  have hi : i.1 < n := i.isLt
  have hk : k.1 < n := k.isLt
  have hi_rev : i.rev.1 = n - (i.1 + 1) := Fin.val_rev i
  have hik' : i.rev.1 < k.1 := hik
  by_cases hcr : c = r.rev
  · subst hcr
    rw [ite_eq_left rfl]
    have hr : r.1 < n - i.1 := r.isLt
    have hr_rev : r.rev.1 = n - i.1 - (r.1 + 1) := Fin.val_rev r
    have hsum : (i.1 + r.1) + (k.1 - i.rev.1 + r.rev.1) = i.1 + k.1 := by omega
    have hrow_lt : i.1 + r.1 < n := by omega
    have hcol_lt : k.1 - i.rev.1 + r.rev.1 < n := by omega
    have hc_in : inSectionCoord Q ψ α
        (⟨i.1 + r.1, hrow_lt⟩, ⟨k.1 - i.rev.1 + r.rev.1, hcol_lt⟩) := by
      refine ⟨fun _ ↦ ?_, fun h ↦ False.elim (hbelow h)⟩
      simp only [Fin.le_def, Fin.val_rev]
      omega
    rw [secVarMatrix_apply_of_inSectionCoord Q ψ K α hc_in, evalAntiDiagBlock,
      MvPolynomial.aeval_X, ite_eq_left ⟨rfl, hsum, Nat.le_add_right _ _⟩]
  · rw [ite_eq_right hcr]
    have hc : c.1 < n - i.1 := c.isLt
    have hr : r.1 < n - i.1 := r.isLt
    have hr_rev : r.rev.1 = n - i.1 - (r.1 + 1) := Fin.val_rev r
    have hne_val : c.1 ≠ r.rev.1 := Fin.val_ne_of_ne hcr
    have hsum_ne : (i.1 + r.1) + (k.1 - i.rev.1 + c.1) ≠ i.1 + k.1 := by omega
    have hrow_lt : i.1 + r.1 < n := by omega
    have hcol_lt : k.1 - i.rev.1 + c.1 < n := by omega
    by_cases hc_in : inSectionCoord Q ψ α
        (⟨i.1 + r.1, hrow_lt⟩, ⟨k.1 - i.rev.1 + c.1, hcol_lt⟩)
    · rw [secVarMatrix_apply_of_inSectionCoord Q ψ K α hc_in, evalAntiDiagBlock,
        MvPolynomial.aeval_X, ite_eq_right (fun h ↦ hsum_ne h.2.1)]
    · rw [secVarMatrix_apply_of_not_inSectionCoord Q ψ K α hc_in, map_zero]

private lemma exists_eval_submatrixBlockN_eq_antiDiagOne (Q : Quiver) (ψ : Q.V → Q.A)
    (K : Type*) [Field K] {n : ℕ} (α : Q.A) (i k : Fin n) (hik : k < i.rev)
    (habove : ψ (Q.t α) ≠ α) :
    ∃ ev : SectionPoly Q ψ K n →ₐ[K] K,
      (Matrix.submatrixBlockN i k hik (secVarMatrix Q ψ K n α)).map ev =
        Matrix.antiDiagOne K (k.1 + 1) := by
  refine ⟨evalAntiDiagBlock Q ψ K n α (i.1 + k.1) i.1, ?_⟩
  ext r c
  simp only [Matrix.map_apply, Matrix.submatrixBlockN_apply, Matrix.antiDiagOne_apply]
  have hi : i.1 < n := i.isLt
  have hk : k.1 < n := k.isLt
  have hik' : k.1 < i.rev.1 := hik
  simp only [Fin.val_rev] at hik'
  by_cases hcr : c = r.rev
  · subst hcr
    rw [ite_eq_left rfl]
    have hr : r.1 < k.1 + 1 := r.isLt
    have hr_rev : r.rev.1 = k.1 + 1 - (r.1 + 1) := Fin.val_rev r
    have hsum : (i.1 + r.1) + r.rev.1 = i.1 + k.1 := by omega
    have hrow_lt : i.1 + r.1 < n := by omega
    have hcol_lt : r.rev.1 < n := by omega
    have hc_in : inSectionCoord Q ψ α (⟨i.1 + r.1, hrow_lt⟩, ⟨r.rev.1, hcol_lt⟩) := by
      refine ⟨fun ht ↦ False.elim (habove ht), fun _ ↦ ?_⟩
      simp only [Fin.le_def, Fin.val_rev]
      omega
    rw [secVarMatrix_apply_of_inSectionCoord Q ψ K α hc_in, evalAntiDiagBlock,
      MvPolynomial.aeval_X, ite_eq_left ⟨rfl, hsum, Nat.le_add_right _ _⟩]
  · rw [ite_eq_right hcr]
    have hc : c.1 < k.1 + 1 := c.isLt
    have hr : r.1 < k.1 + 1 := r.isLt
    have hr_rev : r.rev.1 = k.1 + 1 - (r.1 + 1) := Fin.val_rev r
    have hne_val : c.1 ≠ r.rev.1 := Fin.val_ne_of_ne hcr
    have hsum_ne : (i.1 + r.1) + c.1 ≠ i.1 + k.1 := by omega
    have hrow_lt : i.1 + r.1 < n := by omega
    have hcol_lt : c.1 < n := by omega
    by_cases hc_in : inSectionCoord Q ψ α (⟨i.1 + r.1, hrow_lt⟩, ⟨c.1, hcol_lt⟩)
    · rw [secVarMatrix_apply_of_inSectionCoord Q ψ K α hc_in, evalAntiDiagBlock,
        MvPolynomial.aeval_X, ite_eq_right (fun h ↦ hsum_ne h.2.1)]
    · rw [secVarMatrix_apply_of_not_inSectionCoord Q ψ K α hc_in, map_zero]

end SectionMatrixProperties

/-! ### 3. Generating System $\mathbb{P}_\alpha \sqcup \mathbb{D}_\alpha$ and Main Theorem -/

section GeneratingSystem

/-- An arrow-selection map `ψ : Q.V → Q.A` is **incident** if for every vertex `v`, the chosen
arrow `ψ v` starts or terminates at `v` (Section 2, line 150). -/
def IsIncidentSelection (Q : Quiver) (ψ : Q.V → Q.A) : Prop :=
  ∀ v : Q.V, Q.s (ψ v) = v ∨ Q.t (ψ v) = v

/-- Definitional expansion of `IsIncidentSelection`. -/
theorem isIncidentSelection_def (Q : Quiver) (ψ : Q.V → Q.A) :
    IsIncidentSelection Q ψ ↔ ∀ v : Q.V, Q.s (ψ v) = v ∨ Q.t (ψ v) = v :=
  Iff.rfl

/-- The canonical polynomial $U_Q$-invariant generator in `QuiverPoly Q K n` attached to each
unconstrained section coordinate `c = ⟨α, ⟨(i, j), hc⟩⟩ : SectionCoord Q ψ n`:
- on the anti-diagonal (`i.rev = j`): $D_i(X_\alpha) \in \mathbb{D}_\alpha$;
- below the anti-diagonal (`i.rev < j`): $P_{ij}(X_\alpha, X_\beta)$ or
  $R^-_{ij}(X_\alpha, X_\beta)$ with $\beta = \psi(s(\alpha))$ ($\mathbb{P}_{s(\alpha)}$);
- above the anti-diagonal (`j < i.rev`): $R^+_{ij}(X_\gamma, X_\alpha)$ or
  $P_{i', j'}(X_\gamma, X_\alpha)$ with $\gamma = \psi(t(\alpha))$ ($\mathbb{P}_{t(\alpha)}$). -/
noncomputable def genPolyAux (Q : Quiver) (ψ : Q.V → Q.A) (K : Type*) [CommRing K] (n : ℕ)
    (c : SectionCoord Q ψ n) : QuiverPoly Q K n := by
  classical
  rcases c with ⟨α, ⟨⟨i, j⟩, _hc⟩⟩
  exact if hdiag : i.rev = j then
    minorDQuiver Q K n α i
  else if hbelow : i.rev < j then
    let β : Q.A := ψ (Q.s α)
    if Q.t β = Q.s α then
      polyPQuiver Q K n α β i j hbelow
    else
      polyRMinusQuiver Q K n α β i j hbelow
  else
    have habove : j < i.rev := lt_of_le_of_ne (not_lt.mp hbelow) (Ne.symm hdiag)
    have habove_rev : (i.rev).rev < j.rev := Fin.rev_lt_rev.mpr habove
    let γ : Q.A := ψ (Q.t α)
    if Q.t γ = Q.t α then
      polyRPlusQuiver Q K n γ α i j habove
    else
      polyPQuiver Q K n γ α i.rev j.rev habove_rev

/-- Every generator `genPolyAux Q ψ K n c` belongs to `polyInvariants Q K n`. -/
theorem genPolyAux_mem_polyInvariants (Q : Quiver) (ψ : Q.V → Q.A) (hψ : IsIncidentSelection Q ψ)
    (K : Type*) [CommRing K] (n : ℕ) (c : SectionCoord Q ψ n) :
    genPolyAux Q ψ K n c ∈ polyInvariants Q K n := by
  classical
  rcases c with ⟨α, ⟨⟨i, j⟩, _hc⟩⟩
  dsimp only [genPolyAux]
  by_cases hdiag : i.rev = j
  · rw [dite_eq_left hdiag]
    exact minorDQuiver_mem_polyInvariants Q K n α i
  · rw [dite_eq_right hdiag]
    by_cases hbelow : i.rev < j
    · rw [dite_eq_left hbelow]
      by_cases htβ : Q.t (ψ (Q.s α)) = Q.s α
      · rw [ite_eq_left htβ]
        exact polyPQuiver_mem_polyInvariants Q K n htβ i j hbelow
      · rw [ite_eq_right htβ]
        have hsβ : Q.s (ψ (Q.s α)) = Q.s α := (hψ (Q.s α)).resolve_right htβ
        exact polyRMinusQuiver_mem_polyInvariants Q K n hsβ i j hbelow
    · rw [dite_eq_right hbelow]
      by_cases htγ : Q.t (ψ (Q.t α)) = Q.t α
      · rw [ite_eq_left htγ]
        exact polyRPlusQuiver_mem_polyInvariants Q K n htγ i j _
      · rw [ite_eq_right htγ]
        have hsγ : Q.s (ψ (Q.t α)) = Q.t α := (hψ (Q.t α)).resolve_right htγ
        exact polyPQuiver_mem_polyInvariants Q K n hsγ.symm i.rev j.rev _

/-- The canonical rational $U_Q$-invariant generator in `ratInvariants Q K n` attached to
`c : SectionCoord Q ψ n`, forming the system $\bigcup_{\alpha \in A}(\mathbb{P}_\alpha \sqcup
\mathbb{D}_\alpha)$. -/
noncomputable def genPoly (Q : Quiver) (ψ : Q.V → Q.A) (hψ : IsIncidentSelection Q ψ)
    (K : Type*) [Field K] (n : ℕ) (c : SectionCoord Q ψ n) : ratInvariants Q K n :=
  ⟨algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) (genPolyAux Q ψ K n c),
    algebraMap_mem_ratInvariants (genPolyAux_mem_polyInvariants Q ψ hψ K n c)⟩

/-- Definitional expansion of `genPoly`. -/
theorem genPoly_def (Q : Quiver) (ψ : Q.V → Q.A) (hψ : IsIncidentSelection Q ψ)
    (K : Type*) [Field K] (n : ℕ) (c : SectionCoord Q ψ n) :
    genPoly Q ψ hψ K n c =
      ⟨algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n) (genPolyAux Q ψ K n c),
        algebraMap_mem_ratInvariants (genPolyAux_mem_polyInvariants Q ψ hψ K n c)⟩ :=
  rfl

private lemma secVarMatrix_aeval_prec_mem_adjoin {Q : Quiver} {ψ : Q.V → Q.A} {K : Type*}
    [Field K] {n : ℕ} (F : IntermediateField K (SectionRatFunc Q ψ K n)) (α : Q.A)
    (p : Fin n × Fin n)
    (ih : ∀ q : Fin n × Fin n, Matrix.EntryPrec q p →
      algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
        (secVarMatrix Q ψ K n α q.1 q.2) ∈ F)
    (P : MvPolynomial {q : Fin n × Fin n // Matrix.EntryPrec q p} K) :
    algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
      (MvPolynomial.aeval (fun q ↦ secVarMatrix Q ψ K n α q.1.1 q.1.2) P) ∈ F := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C,
      ← IsScalarTower.algebraMap_apply K (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)]
    exact algebraMap_mem F c
  | add P₁ P₂ h₁ h₂ =>
    rw [map_add, map_add]
    exact add_mem h₁ h₂
  | mul_X P₁ q h₁ =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X]
    exact mul_mem h₁ (ih q.1 q.2)

private lemma coord_mem_adjoin_of_isTriangularEntry {Q : Quiver} {ψ : Q.V → Q.A} {K : Type*}
    [Field K] {n : ℕ} (F : IntermediateField K (SectionRatFunc Q ψ K n)) (α : Q.A)
    (p : Fin n × Fin n) {val : SectionPoly Q ψ K n}
    (hval : algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n) val ∈ F)
    (htri : Matrix.IsTriangularEntry K (secVarMatrix Q ψ K n α) p val)
    (ih : ∀ q : Fin n × Fin n, Matrix.EntryPrec q p →
      algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
        (secVarMatrix Q ψ K n α q.1 q.2) ∈ F) :
    algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
      (secVarMatrix Q ψ K n α p.1 p.2) ∈ F := by
  obtain ⟨S, R, hS0, hdecomp⟩ := htri
  let φ := algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
  have hφ_inj : Function.Injective φ :=
    IsFractionRing.injective (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
  have hS_mem : φ (MvPolynomial.aeval (fun q ↦ secVarMatrix Q ψ K n α q.1.1 q.1.2) S) ∈ F :=
    secVarMatrix_aeval_prec_mem_adjoin F α p ih S
  have hR_mem : φ (MvPolynomial.aeval (fun q ↦ secVarMatrix Q ψ K n α q.1.1 q.1.2) R) ∈ F :=
    secVarMatrix_aeval_prec_mem_adjoin F α p ih R
  have hS_ne : φ (MvPolynomial.aeval (fun q ↦ secVarMatrix Q ψ K n α q.1.1 q.1.2) S) ≠ 0 :=
    (map_ne_zero_iff φ hφ_inj).mpr hS0
  have heq : φ val =
      φ (secVarMatrix Q ψ K n α p.1 p.2) *
        φ (MvPolynomial.aeval (fun q ↦ secVarMatrix Q ψ K n α q.1.1 q.1.2) S) +
      φ (MvPolynomial.aeval (fun q ↦ secVarMatrix Q ψ K n α q.1.1 q.1.2) R) := by
    rw [hdecomp, map_add, map_mul]
  have hsolve : φ (secVarMatrix Q ψ K n α p.1 p.2) =
      (φ val - φ (MvPolynomial.aeval (fun q ↦ secVarMatrix Q ψ K n α q.1.1 q.1.2) R)) /
        φ (MvPolynomial.aeval (fun q ↦ secVarMatrix Q ψ K n α q.1.1 q.1.2) S) := by
    rw [heq, add_sub_cancel_right, mul_div_cancel_right₀ _ hS_ne]
  rw [hsolve]
  exact div_mem (sub_mem hval hR_mem) hS_mem

private lemma lowerLeftMinor_secVarMatrix_mem_adjoin (Q : Quiver) (ψ : Q.V → Q.A)
    (hψ : IsIncidentSelection Q ψ) (K : Type*) [Field K] [Infinite K] (n : ℕ) (γ : Q.A)
    (m : Fin n) :
    algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
      (Matrix.lowerLeftMinor m (secVarMatrix Q ψ K n γ)) ∈
      IntermediateField.adjoin K
        (Set.range fun c : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c)) := by
  let c : SectionCoord Q ψ n := ⟨γ, ⟨(m, m.rev), inSectionCoord_antiDiag Q ψ γ m⟩⟩
  have h1 : restrictRat Q ψ K n (genPoly Q ψ hψ K n c) ∈
      IntermediateField.adjoin K
        (Set.range fun c : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c)) :=
    SetLike.mem_coe.mp (IntermediateField.subset_adjoin K _ (Set.mem_range_self c))
  have hgen : genPolyAux Q ψ K n c = minorDQuiver Q K n γ m := by
    classical
    dsimp only [genPolyAux, c]
    rw [dite_eq_left rfl]
  have hgen_mem : genPoly Q ψ hψ K n c =
      ⟨algebraMap _ _ (minorDQuiver Q K n γ m),
        algebraMap_mem_ratInvariants (minorDQuiver_mem_polyInvariants Q K n γ m)⟩ := by
    apply Subtype.ext
    rw [genPoly_def]
    exact congrArg (algebraMap (QuiverPoly Q K n) (QuiverRatFunc Q K n)) hgen
  rw [hgen_mem,
    restrictRat_algebraMap Q ψ K n
      ⟨minorDQuiver Q K n γ m, minorDQuiver_mem_polyInvariants Q K n γ m⟩,
    restrictPoly_minorDQuiver] at h1
  exact h1

private lemma factor_mem_adjoin_of_signed_minor_mul_mem {Q : Quiver} {ψ : Q.V → Q.A}
    (hψ : IsIncidentSelection Q ψ) {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (γ : Q.A) (m : Fin n) (s : ℕ) {val : SectionPoly Q ψ K n}
    (hprod : algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
      ((-1 : SectionPoly Q ψ K n) ^ s * Matrix.lowerLeftMinor m (secVarMatrix Q ψ K n γ) * val) ∈
      IntermediateField.adjoin K
        (Set.range fun c : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c))) :
    algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n) val ∈
      IntermediateField.adjoin K
        (Set.range fun c : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c)) := by
  let F := IntermediateField.adjoin K
    (Set.range fun c : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c))
  let φ := algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
  have hφ_inj : Function.Injective φ :=
    IsFractionRing.injective (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
  have hD_mem : φ (Matrix.lowerLeftMinor m (secVarMatrix Q ψ K n γ)) ∈ F :=
    lowerLeftMinor_secVarMatrix_mem_adjoin Q ψ hψ K n γ m
  have hD_ne : φ (Matrix.lowerLeftMinor m (secVarMatrix Q ψ K n γ)) ≠ 0 :=
    (map_ne_zero_iff φ hφ_inj).mpr (lowerLeftMinor_secVarMatrix_ne_zero Q ψ K n γ m)
  have hsign_mem : φ ((-1 : SectionPoly Q ψ K n) ^ s) ∈ F := by
    rw [map_pow, map_neg, map_one]
    exact pow_mem (neg_mem (one_mem F)) s
  have hsign_ne : φ ((-1 : SectionPoly Q ψ K n) ^ s) ≠ 0 := by
    rw [map_pow, map_neg, map_one]
    exact pow_ne_zero s (neg_ne_zero.mpr one_ne_zero)
  have hcoeff_mem : φ ((-1 : SectionPoly Q ψ K n) ^ s *
      Matrix.lowerLeftMinor m (secVarMatrix Q ψ K n γ)) ∈ F := by
    rw [map_mul]
    exact mul_mem hsign_mem hD_mem
  have hcoeff_ne : φ ((-1 : SectionPoly Q ψ K n) ^ s *
      Matrix.lowerLeftMinor m (secVarMatrix Q ψ K n γ)) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hsign_ne hD_ne
  have hdiv : φ val =
      φ ((-1 : SectionPoly Q ψ K n) ^ s * Matrix.lowerLeftMinor m (secVarMatrix Q ψ K n γ) * val) /
        φ ((-1 : SectionPoly Q ψ K n) ^ s * Matrix.lowerLeftMinor m (secVarMatrix Q ψ K n γ)) := by
    rw [map_mul, mul_div_cancel_left₀ _ hcoeff_ne]
  rw [hdiv]
  exact div_mem hprod hcoeff_mem

private lemma restrictRat_genPolyAux_mem_adjoin (Q : Quiver) (ψ : Q.V → Q.A)
    (hψ : IsIncidentSelection Q ψ) (K : Type*) [Field K] [Infinite K] (n : ℕ)
    (c : SectionCoord Q ψ n) :
    algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
      (restrictPoly Q ψ K n (genPolyAux Q ψ K n c)) ∈
      IntermediateField.adjoin K
        (Set.range fun c' : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c')) := by
  have h1 : restrictRat Q ψ K n (genPoly Q ψ hψ K n c) ∈
      IntermediateField.adjoin K
        (Set.range fun c' : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c')) :=
    SetLike.mem_coe.mp (IntermediateField.subset_adjoin K _ (Set.mem_range_self c))
  let f : polyInvariants Q K n :=
    ⟨genPolyAux Q ψ K n c, genPolyAux_mem_polyInvariants Q ψ hψ K n c⟩
  rwa [genPoly_def, restrictRat_algebraMap Q ψ K n f] at h1

private lemma secVarMatrix_below_mem_adjoin (Q : Quiver) (ψ : Q.V → Q.A)
    (hψ : IsIncidentSelection Q ψ) (K : Type*) [Field K] [Infinite K] (n : ℕ) (γ : Q.A)
    (i j : Fin n) (hc : inSectionCoord Q ψ γ (i, j)) (hbelow : i.rev < j)
    (ih : ∀ q : Fin n × Fin n, Matrix.EntryPrec q (i, j) →
      algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
        (secVarMatrix Q ψ K n γ q.1 q.2) ∈
        IntermediateField.adjoin K
          (Set.range fun c : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c))) :
    algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
      (secVarMatrix Q ψ K n γ i j) ∈
      IntermediateField.adjoin K
        (Set.range fun c : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c)) := by
  let F := IntermediateField.adjoin K
    (Set.range fun c : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c))
  let c : SectionCoord Q ψ n := ⟨γ, ⟨(i, j), hc⟩⟩
  have hgen_mem : algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
      (restrictPoly Q ψ K n (genPolyAux Q ψ K n c)) ∈ F :=
    restrictRat_genPolyAux_mem_adjoin Q ψ hψ K n c
  have hdiag : i.rev ≠ j := ne_of_lt hbelow
  let β : Q.A := ψ (Q.s γ)
  by_cases htβ : Q.t β = Q.s γ
  · have hgen_eq : genPolyAux Q ψ K n c = polyPQuiver Q K n γ β i j hbelow := by
      classical
      dsimp only [genPolyAux, c]
      rw [dite_eq_right hdiag, dite_eq_left hbelow, ite_eq_left htβ]
    rw [hgen_eq, restrictPoly_polyPQuiver] at hgen_mem
    have hβ_low : Matrix.IsLowerAntiTriangular (secVarMatrix Q ψ K n β) :=
      secVarMatrix_isLowerAntiTriangular_of_eq_target Q ψ K n (htβ.symm ▸ rfl)
    rw [Matrix.polyP_of_isLowerAntiTriangular hβ_low] at hgen_mem
    have hgen_mem' :
        algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
          ((-1 : SectionPoly Q ψ K n) ^ 0 *
            Matrix.lowerLeftMinor j (secVarMatrix Q ψ K n β) *
            Matrix.minorM i j hbelow.le (secVarMatrix Q ψ K n γ)) ∈ F := by
      simpa [mul_comm] using hgen_mem
    have hminor_mem := factor_mem_adjoin_of_signed_minor_mul_mem hψ β j 0 hgen_mem'
    exact coord_mem_adjoin_of_isTriangularEntry F γ (i, j) hminor_mem
      (Matrix.isTriangularEntry_minorM (secVarMatrix Q ψ K n γ) i j hbelow.le
        (fun m _ ↦ lowerLeftMinor_secVarMatrix_ne_zero Q ψ K n γ m)) ih
  · have hgen_eq : genPolyAux Q ψ K n c = polyRMinusQuiver Q K n γ β i j hbelow := by
      classical
      dsimp only [genPolyAux, c]
      rw [dite_eq_right hdiag, dite_eq_left hbelow, ite_eq_right htβ]
    rw [hgen_eq, restrictPoly_polyRMinusQuiver] at hgen_mem
    have hsβ : Q.s β = Q.s γ := (hψ (Q.s γ)).resolve_right htβ
    have hneβ : Q.s β ≠ Q.t β := by
      rw [hsβ]
      exact Ne.symm htβ
    have hβ_up : Matrix.IsUpperAntiTriangular (secVarMatrix Q ψ K n β) :=
      secVarMatrix_isUpperAntiTriangular_of_eq_source_ne_target Q ψ K n hneβ (hsβ.symm ▸ rfl)
    rw [Matrix.polyRMinus_of_isUpperAntiTriangular hβ_up] at hgen_mem
    have hi : i.1 < n := i.isLt
    have hlt : i.rev.1 < j.1 := hbelow
    simp only [Fin.val_rev] at hlt
    let idxY : Fin n := ⟨n - (j.1 - i.rev.1), by
      simp only [Fin.val_rev]
      omega⟩
    have hgen_mem' :
        algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
          ((-1 : SectionPoly Q ψ K n) ^ ((n - i.1) * (j.1 - i.rev.1)) *
            Matrix.lowerLeftMinor idxY (secVarMatrix Q ψ K n β) *
            Matrix.minorBlockM i j hbelow (secVarMatrix Q ψ K n γ)) ∈ F := by
      have h1 :
          (-1 : SectionPoly Q ψ K n) ^ ((n - i.1) * (j.1 - i.rev.1)) *
            Matrix.minorBlockM i j hbelow (secVarMatrix Q ψ K n γ) *
            Matrix.lowerLeftMinor idxY (secVarMatrix Q ψ K n β) =
          (-1 : SectionPoly Q ψ K n) ^ ((n - i.1) * (j.1 - i.rev.1)) *
            Matrix.lowerLeftMinor idxY (secVarMatrix Q ψ K n β) *
            Matrix.minorBlockM i j hbelow (secVarMatrix Q ψ K n γ) :=
        mul_right_comm _ _ _
      dsimp only [idxY] at h1
      simpa only [h1] using hgen_mem
    have hminor_mem := factor_mem_adjoin_of_signed_minor_mul_mem hψ β idxY
      ((n - i.1) * (j.1 - i.rev.1)) hgen_mem'
    have hbelow_cond : ¬ (Q.s γ ≠ Q.t γ ∧ ψ (Q.s γ) = γ) :=
      fun h ↦ not_le_of_gt hbelow (hc.2 h)
    exact coord_mem_adjoin_of_isTriangularEntry F γ (i, j) hminor_mem
      (Matrix.isTriangularEntry_minorBlockM (secVarMatrix Q ψ K n γ) i j hbelow
        (exists_eval_submatrixBlockM_eq_antiDiagOne Q ψ K γ i j hbelow hbelow_cond)) ih

private lemma secVarMatrix_above_mem_adjoin (Q : Quiver) (ψ : Q.V → Q.A)
    (hψ : IsIncidentSelection Q ψ) (K : Type*) [Field K] [Infinite K] (n : ℕ) (γ : Q.A)
    (i j : Fin n) (hc : inSectionCoord Q ψ γ (i, j)) (habove : j < i.rev)
    (ih : ∀ q : Fin n × Fin n, Matrix.EntryPrec q (i, j) →
      algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
        (secVarMatrix Q ψ K n γ q.1 q.2) ∈
        IntermediateField.adjoin K
          (Set.range fun c : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c))) :
    algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
      (secVarMatrix Q ψ K n γ i j) ∈
      IntermediateField.adjoin K
        (Set.range fun c : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c)) := by
  let F := IntermediateField.adjoin K
    (Set.range fun c : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c))
  let c : SectionCoord Q ψ n := ⟨γ, ⟨(i, j), hc⟩⟩
  have hgen_mem : algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
      (restrictPoly Q ψ K n (genPolyAux Q ψ K n c)) ∈ F :=
    restrictRat_genPolyAux_mem_adjoin Q ψ hψ K n c
  have hdiag : i.rev ≠ j := ne_of_gt habove
  have hbelow : ¬ i.rev < j := not_lt_of_gt habove
  let δ : Q.A := ψ (Q.t γ)
  by_cases htδ : Q.t δ = Q.t γ
  · have hgen_eq : genPolyAux Q ψ K n c = polyRPlusQuiver Q K n δ γ i j habove := by
      classical
      dsimp only [genPolyAux, c]
      rw [dite_eq_right hdiag, dite_eq_right hbelow, ite_eq_left htδ]
    rw [hgen_eq, restrictPoly_polyRPlusQuiver] at hgen_mem
    have hδ_low : Matrix.IsLowerAntiTriangular (secVarMatrix Q ψ K n δ) :=
      secVarMatrix_isLowerAntiTriangular_of_eq_target Q ψ K n (htδ.symm ▸ rfl)
    rw [Matrix.polyRPlus_of_isLowerAntiTriangular hδ_low] at hgen_mem
    have hi : i.1 < n := i.isLt
    have hlt : j.1 < i.rev.1 := habove
    simp only [Fin.val_rev] at hlt
    let idxZ : Fin n := ⟨i.1 + j.1 + 1, by omega⟩
    have hminor_mem := factor_mem_adjoin_of_signed_minor_mul_mem hψ δ idxZ
      ((j.1 + 1) * (i.rev.1 - j.1)) hgen_mem
    have habove_cond : ψ (Q.t γ) ≠ γ := fun h ↦ not_le_of_gt habove (hc.1 h)
    exact coord_mem_adjoin_of_isTriangularEntry F γ (i, j) hminor_mem
      (Matrix.isTriangularEntry_minorBlockN (secVarMatrix Q ψ K n γ) i j habove
        (exists_eval_submatrixBlockN_eq_antiDiagOne Q ψ K γ i j habove habove_cond)) ih
  · have habove_rev : (i.rev).rev < j.rev := Fin.rev_lt_rev.mpr habove
    have hgen_eq :
        genPolyAux Q ψ K n c = polyPQuiver Q K n δ γ i.rev j.rev habove_rev := by
      classical
      dsimp only [genPolyAux, c]
      rw [dite_eq_right hdiag, dite_eq_right hbelow, ite_eq_right htδ]
    rw [hgen_eq, restrictPoly_polyPQuiver] at hgen_mem
    have hsδ : Q.s δ = Q.t γ := (hψ (Q.t γ)).resolve_right htδ
    have hneδ : Q.s δ ≠ Q.t δ := by
      rw [hsδ]
      exact Ne.symm htδ
    have hδ_up : Matrix.IsUpperAntiTriangular (secVarMatrix Q ψ K n δ) :=
      secVarMatrix_isUpperAntiTriangular_of_eq_source_ne_target Q ψ K n hneδ (hsδ.symm ▸ rfl)
    rw [Matrix.polyP_of_isUpperAntiTriangular hδ_up] at hgen_mem
    have hgen_mem' :
        algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
          ((-1 : SectionPoly Q ψ K n) ^ 0 *
            Matrix.lowerLeftMinor i.rev (secVarMatrix Q ψ K n δ) *
            Matrix.minorN i.rev.rev j.rev habove_rev.le (secVarMatrix Q ψ K n γ)) ∈ F := by
      rwa [pow_zero, one_mul]
    have hminor_mem := factor_mem_adjoin_of_signed_minor_mul_mem hψ δ i.rev 0 hgen_mem'
    have htri : Matrix.IsTriangularEntry K (secVarMatrix Q ψ K n γ) (i, j)
        (Matrix.minorN i.rev.rev j.rev habove_rev.le (secVarMatrix Q ψ K n γ)) := by
      have htri0 := Matrix.isTriangularEntry_minorN (K := K) (secVarMatrix Q ψ K n γ)
        i.rev.rev j.rev habove_rev.le
        (fun m _ ↦ lowerLeftMinor_secVarMatrix_ne_zero Q ψ K n γ m)
      have hij : (i.rev.rev, j.rev.rev) = (i, j) := Prod.ext (Fin.rev_rev i) (Fin.rev_rev j)
      rwa [hij] at htri0
    exact coord_mem_adjoin_of_isTriangularEntry F γ (i, j) hminor_mem htri ih

private lemma secVarMatrix_mem_adjoin_genPoly (Q : Quiver) (ψ : Q.V → Q.A)
    (hψ : IsIncidentSelection Q ψ) (K : Type*) [Field K] [Infinite K] (n : ℕ)
    (p : Fin n × Fin n) (α : Q.A) :
    algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
      (secVarMatrix Q ψ K n α p.1 p.2) ∈
      IntermediateField.adjoin K
        (Set.range fun c : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c)) := by
  let F := IntermediateField.adjoin K
    (Set.range fun c : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c))
  refine Matrix.wellFounded_entryPrec.induction
    (C := fun q : Fin n × Fin n ↦ ∀ γ : Q.A,
      algebraMap (SectionPoly Q ψ K n) (SectionRatFunc Q ψ K n)
        (secVarMatrix Q ψ K n γ q.1 q.2) ∈ F)
    p (fun q ih γ ↦ ?_) α
  rcases q with ⟨i, j⟩
  by_cases hc : inSectionCoord Q ψ γ (i, j)
  · by_cases hdiag : i.rev = j
    · subst hdiag
      let c : SectionCoord Q ψ n := ⟨γ, ⟨(i, i.rev), hc⟩⟩
      have hgen_mem := restrictRat_genPolyAux_mem_adjoin Q ψ hψ K n c
      have hgen_eq : genPolyAux Q ψ K n c = minorDQuiver Q K n γ i := by
        classical
        dsimp only [genPolyAux, c]
        rw [dite_eq_left rfl]
      rw [hgen_eq, restrictPoly_minorDQuiver] at hgen_mem
      exact coord_mem_adjoin_of_isTriangularEntry F γ (i, i.rev) hgen_mem
        (Matrix.isTriangularEntry_lowerLeftMinor (secVarMatrix Q ψ K n γ) i
          (fun m _ ↦ lowerLeftMinor_secVarMatrix_ne_zero Q ψ K n γ m))
        (fun r hrp ↦ ih r hrp γ)
    · by_cases hbelow : i.rev < j
      · exact secVarMatrix_below_mem_adjoin Q ψ hψ K n γ i j hc hbelow (fun r hrp ↦ ih r hrp γ)
      · have habove : j < i.rev := lt_of_le_of_ne (not_lt.mp hbelow) (Ne.symm hdiag)
        exact secVarMatrix_above_mem_adjoin Q ψ hψ K n γ i j hc habove (fun r hrp ↦ ih r hrp γ)
  · rw [secVarMatrix_apply_of_not_inSectionCoord Q ψ K γ hc, map_zero]
    exact zero_mem F

/-- The restricted generating family $\pi(\bigcup_{\alpha \in A}(\mathbb{P}_\alpha \sqcup
\mathbb{D}_\alpha))$ generates the entire rational function field `SectionRatFunc Q ψ K n` over
an infinite field `K` (Propositions `prop-sal` and `prop-tal`). -/
theorem adjoin_range_restrictRat_genPoly_eq_top (Q : Quiver) (ψ : Q.V → Q.A)
    (hψ : IsIncidentSelection Q ψ) (K : Type*) [Field K] [Infinite K] (n : ℕ) :
    IntermediateField.adjoin K
      (Set.range fun c : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c)) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← MvPolynomial.adjoin_range_fractionRingX_eq_top K (SectionCoord Q ψ n),
    IntermediateField.adjoin_le_iff]
  rintro _ ⟨c, rfl⟩
  rw [MvPolynomial.fractionRingX_apply,
    ← secVarMatrix_apply_of_inSectionCoord Q ψ K c.1 c.2.2]
  exact secVarMatrix_mem_adjoin_genPoly Q ψ hψ K n c.2.1 c.1

/-- Over an infinite field `K`, the restriction map `restrictRat Q ψ K n` from
`ratInvariants Q K n` to `SectionRatFunc Q ψ K n` is surjective (Theorem 3.7). -/
theorem restrictRat_surjective (Q : Quiver) (ψ : Q.V → Q.A) (hψ : IsIncidentSelection Q ψ)
    (K : Type*) [Field K] [Infinite K] (n : ℕ) :
    Function.Surjective (restrictRat Q ψ K n) := by
  intro y
  have hy : y ∈ (⊤ : IntermediateField K (SectionRatFunc Q ψ K n)) := trivial
  rw [← adjoin_range_restrictRat_genPoly_eq_top Q ψ hψ K n] at hy
  have hle :
      IntermediateField.adjoin K
        (Set.range fun c : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c)) ≤
      (restrictRat Q ψ K n).fieldRange := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    exact ⟨genPoly Q ψ hψ K n c, rfl⟩
  exact hle hy

/-- **Theorem 3.7 — Field Isomorphism**: Over an infinite field `K`, the
restriction homomorphism $\pi : K(\mathcal{H})^{U_Q} \to K(\mathcal{S})$ is a $K$-algebra
isomorphism. -/
noncomputable def restrictRatEquiv (Q : Quiver) (ψ : Q.V → Q.A) (hψ : IsIncidentSelection Q ψ)
    (K : Type*) [Field K] [Infinite K] (n : ℕ) :
    ratInvariants Q K n ≃ₐ[K] SectionRatFunc Q ψ K n :=
  AlgEquiv.ofBijective (restrictRat Q ψ K n)
    ⟨restrictRat_injective Q ψ K n, restrictRat_surjective Q ψ hψ K n⟩

@[simp]
theorem restrictRatEquiv_apply (Q : Quiver) (ψ : Q.V → Q.A) (hψ : IsIncidentSelection Q ψ)
    (K : Type*) [Field K] [Infinite K] (n : ℕ) (x : ratInvariants Q K n) :
    restrictRatEquiv Q ψ hψ K n x = restrictRat Q ψ K n x :=
  rfl

/-- The restricted generating family $\pi(\bigcup_{\alpha \in A}(\mathbb{P}_\alpha \sqcup
\mathbb{D}_\alpha))$ is a transcendence basis of `SectionRatFunc Q ψ K n` over `K`. -/
theorem isTranscendenceBasis_restrictRat_genPoly (Q : Quiver) [Finite Q.A] (ψ : Q.V → Q.A)
    (hψ : IsIncidentSelection Q ψ) (K : Type*) [Field K] [Infinite K] (n : ℕ) :
    IsTranscendenceBasis K
      (fun c : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c)) := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  let g : SectionCoord Q ψ n → SectionRatFunc Q ψ K n :=
    fun c ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c)
  have hadj : IntermediateField.adjoin K (Set.range g) = ⊤ :=
    adjoin_range_restrictRat_genPoly_eq_top Q ψ hψ K n
  have halg_top :
      Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range g)) (SectionRatFunc Q ψ K n) := by
    refine ⟨fun x ↦ ?_⟩
    have hx : x ∈ IntermediateField.adjoin K (Set.range g) := hadj ▸ trivial
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin K (Set.range g))
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range g)) (SectionRatFunc Q ψ K n) :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin K (Set.range g))
      (IntermediateField.adjoin K (Set.range g)) (SectionRatFunc Q ψ K n)
  refine Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K g ?_
  rw [MvPolynomial.trdeg_fractionRing K (SectionCoord Q ψ n)]
  simp

/-- **Theorem 3.7 — Purely Transcendental Rational Function Field
Isomorphism**: Over an infinite field `K`, $K(\mathcal{H})^{U_Q}$ is isomorphic as a $K$-algebra
to the multivariate rational function field `SectionRatFunc Q ψ K n` via the isomorphism sending
the canonical coordinate `MvPolynomial.fractionRingX K (SectionCoord Q ψ n) c` to
`genPoly Q ψ hψ K n c`. -/
noncomputable def freeGeneratorsAlgEquiv (Q : Quiver) [Finite Q.A] (ψ : Q.V → Q.A)
    (hψ : IsIncidentSelection Q ψ) (K : Type*) [Field K] [Infinite K] (n : ℕ) :
    SectionRatFunc Q ψ K n ≃ₐ[K] ratInvariants Q K n :=
  (Matrix.aevalEquivFieldTop
    (isTranscendenceBasis_restrictRat_genPoly Q ψ hψ K n).1
    (adjoin_range_restrictRat_genPoly_eq_top Q ψ hψ K n)).trans
    (restrictRatEquiv Q ψ hψ K n).symm

/-- Image of the canonical coordinate generator
`MvPolynomial.fractionRingX K (SectionCoord Q ψ n) c` under `freeGeneratorsAlgEquiv`. -/
theorem freeGeneratorsAlgEquiv_fractionRingX (Q : Quiver) [Finite Q.A] (ψ : Q.V → Q.A)
    (hψ : IsIncidentSelection Q ψ) (K : Type*) [Field K] [Infinite K] (n : ℕ)
    (c : SectionCoord Q ψ n) :
    freeGeneratorsAlgEquiv Q ψ hψ K n (MvPolynomial.fractionRingX K (SectionCoord Q ψ n) c) =
      genPoly Q ψ hψ K n c := by
  dsimp only [freeGeneratorsAlgEquiv]
  rw [AlgEquiv.trans_apply, Matrix.aevalEquivFieldTop_fractionRingX]
  exact (restrictRatEquiv Q ψ hψ K n).symm_apply_apply (genPoly Q ψ hψ K n c)

/-- **Theorem 3.7 — Transcendence Basis**: Over an infinite field `K`,
the system $\bigcup_{\alpha \in A}(\mathbb{P}_\alpha \sqcup \mathbb{D}_\alpha)$ (`genPoly`) is a
transcendence basis of $K(\mathcal{H})^{U_Q}$ over `K`. -/
theorem isTranscendenceBasis_genPoly (Q : Quiver) [Finite Q.A] (ψ : Q.V → Q.A)
    (hψ : IsIncidentSelection Q ψ) (K : Type*) [Field K] [Infinite K] (n : ℕ) :
    IsTranscendenceBasis K (genPoly Q ψ hψ K n) := by
  have heq :
      (freeGeneratorsAlgEquiv Q ψ hψ K n ∘ MvPolynomial.fractionRingX K (SectionCoord Q ψ n)) =
      genPoly Q ψ hψ K n := by
    funext c
    exact freeGeneratorsAlgEquiv_fractionRingX Q ψ hψ K n c
  rw [← heq]
  exact (freeGeneratorsAlgEquiv Q ψ hψ K n).isTranscendenceBasis_iff.mpr
    (MvPolynomial.isTranscendenceBasis_fractionRingX K (SectionCoord Q ψ n))

/-- **Theorem 3.7 — Algebraic Independence**: Over an infinite field `K`,
the generators $\bigcup_{\alpha \in A}(\mathbb{P}_\alpha \sqcup \mathbb{D}_\alpha)$ (`genPoly`) are
algebraically independent over `K`. -/
theorem algebraicIndependent_genPoly (Q : Quiver) [Finite Q.A] (ψ : Q.V → Q.A)
    (hψ : IsIncidentSelection Q ψ) (K : Type*) [Field K] [Infinite K] (n : ℕ) :
    AlgebraicIndependent K (genPoly Q ψ hψ K n) :=
  (isTranscendenceBasis_genPoly Q ψ hψ K n).1

/-- **Theorem 3.7 — Field Generation**: Over an infinite field `K`, the
generators $\bigcup_{\alpha \in A}(\mathbb{P}_\alpha \sqcup \mathbb{D}_\alpha)$ (`genPoly`)
generate $K(\mathcal{H})^{U_Q}$ as a field extension of `K`. -/
theorem adjoin_range_genPoly_eq_top (Q : Quiver) (ψ : Q.V → Q.A)
    (hψ : IsIncidentSelection Q ψ) (K : Type*) [Field K] [Infinite K] (n : ℕ) :
    IntermediateField.adjoin K (Set.range (genPoly Q ψ hψ K n)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hx : restrictRat Q ψ K n x ∈
      IntermediateField.adjoin K
        (Set.range fun c : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c)) := by
    rw [adjoin_range_restrictRat_genPoly_eq_top Q ψ hψ K n]
    trivial
  have hmap :
      IntermediateField.adjoin K
        (Set.range fun c : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c)) =
      (IntermediateField.adjoin K (Set.range (genPoly Q ψ hψ K n))).map
        (restrictRat Q ψ K n) := by
    have hr :
        (Set.range fun c : SectionCoord Q ψ n ↦ restrictRat Q ψ K n (genPoly Q ψ hψ K n c)) =
          (restrictRat Q ψ K n) '' Set.range (genPoly Q ψ hψ K n) := by
      rw [← Set.range_comp]
      rfl
    rw [hr, IntermediateField.adjoin_map]
  rw [hmap, IntermediateField.mem_map] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  rwa [← restrictRat_injective Q ψ K n hyx]

end GeneratingSystem

/-! ### 4. Worked Examples and Loop-Case Boundary Witness -/

section Examples

private lemma card_sectionCoord_eq_sum {Q : Quiver} [DecidableEq Q.V] [Fintype Q.A]
    [DecidableEq Q.A] (ψ : Q.V → Q.A) (n : ℕ) :
    Fintype.card (SectionCoord Q ψ n) =
    ∑ α : Q.A, ∑ p : Fin n × Fin n,
      if (decide (ψ (Q.t α) = α) → decide (p.1.rev ≤ p.2)) ∧
         (decide (Q.s α ≠ Q.t α) ∧ decide (ψ (Q.s α) = α) → decide (p.2 ≤ p.1.rev))
      then 1 else 0 := by
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : inSectionCoord Q ψ α p
  · have hp' :
        (decide (ψ (Q.t α) = α) → decide (p.1.rev ≤ p.2)) ∧
        (decide (Q.s α ≠ Q.t α) ∧ decide (ψ (Q.s α) = α) → decide (p.2 ≤ p.1.rev)) := by
      refine ⟨fun ht ↦ decide_eq_true (hp.1 (of_decide_eq_true ht)), fun hs ↦ ?_⟩
      exact decide_eq_true
        (hp.2 ⟨of_decide_eq_true hs.1, of_decide_eq_true hs.2⟩)
    rw [ite_eq_left hp, ite_eq_left hp']
  · have hp' :
        ¬ ((decide (ψ (Q.t α) = α) → decide (p.1.rev ≤ p.2)) ∧
           (decide (Q.s α ≠ Q.t α) ∧ decide (ψ (Q.s α) = α) → decide (p.2 ≤ p.1.rev))) := by
      intro h
      apply hp
      refine ⟨fun ht ↦ of_decide_eq_true (h.1 (decide_eq_true ht)), fun hs ↦ ?_⟩
      exact of_decide_eq_true
        (h.2 ⟨decide_eq_true hs.1, decide_eq_true hs.2⟩)
    rw [ite_eq_right hp, ite_eq_right hp']

/-- The 4-vertex, 4-arrow quiver of Example 3.8 (`main.tex` lines 657–659):
- `0` (`α₁`): loop at vertex `0` (`1`);
- `1` (`α₂`): `1 → 0` (`2 → 1`);
- `2` (`α₃`): `2 → 1` (`3 → 2`);
- `3` (`α₄`): `1 → 3` (`2 → 4`). -/
def example38Quiver : Quiver where
  V := Fin 4
  A := Fin 4
  s
    | (0 : Fin 4) => (0 : Fin 4)
    | (1 : Fin 4) => (1 : Fin 4)
    | (2 : Fin 4) => (2 : Fin 4)
    | (3 : Fin 4) => (1 : Fin 4)
  t
    | (0 : Fin 4) => (0 : Fin 4)
    | (1 : Fin 4) => (0 : Fin 4)
    | (2 : Fin 4) => (1 : Fin 4)
    | (3 : Fin 4) => (3 : Fin 4)

/-- The arrow selection $\psi : \{1,2,3,4\} \to \{\alpha_1,\alpha_2,\alpha_3,\alpha_4\}$ of
Example 3.8 (`main.tex` line 667): $\psi(1) = \alpha_1$, $\psi(2) = \psi(4) = \alpha_4$,
$\psi(3) = \alpha_3$. -/
def example38Selection : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 3
  | 2 => 2
  | 3 => 3

/-- `example38Selection` satisfies the incidence condition `IsIncidentSelection`. -/
theorem example38_isIncidentSelection :
    IsIncidentSelection example38Quiver example38Selection := by
  intro v
  dsimp only [example38Quiver] at v ⊢
  fin_cases v <;> decide

/-- Computable decidability of `inSectionCoord` when the quiver's vertex and arrow types have
decidable equality. -/
def decidableInSectionCoord {Q : Quiver} [DecidableEq Q.V] [DecidableEq Q.A]
    (ψ : Q.V → Q.A) {n : ℕ} (α : Q.A) (p : Fin n × Fin n) :
    Decidable (inSectionCoord Q ψ α p) :=
  inferInstanceAs (Decidable
    ((ψ (Q.t α) = α → p.1.rev ≤ p.2) ∧ (Q.s α ≠ Q.t α ∧ ψ (Q.s α) = α → p.2 ≤ p.1.rev)))

/-- At $n = 2$, the section $\mathcal{S} = \mathcal{S}^-(2) \oplus \mathrm{Mat}(2) \oplus
\mathcal{S}^+(2) \oplus \Lambda(2)$ of Example 3.8 has $3 + 4 + 3 + 2 = 12$ free generators. -/
theorem example38_card_sectionCoord_two :
    let _ : Fintype example38Quiver.A := inferInstanceAs (Fintype (Fin 4))
    let _ : ∀ α, DecidablePred (inSectionCoord example38Quiver example38Selection α) :=
      fun α p ↦ @decidableInSectionCoord example38Quiver
        (inferInstanceAs (DecidableEq (Fin 4)))
        (inferInstanceAs (DecidableEq (Fin 4)))
        example38Selection 2 α p
    Fintype.card (SectionCoord example38Quiver example38Selection 2) = 12 := by
  have hcard := @card_sectionCoord_eq_sum example38Quiver
    (inferInstanceAs (DecidableEq (Fin 4)))
    (inferInstanceAs (Fintype (Fin 4)))
    (inferInstanceAs (DecidableEq (Fin 4)))
    example38Selection 2
  refine (congrArg (@Fintype.card (SectionCoord example38Quiver example38Selection 2))
    (Subsingleton.elim _ _)).trans (hcard.trans ?_)
  dsimp only [example38Quiver, example38Selection]
  decide

/-- Concrete instantiation of Theorem 3.7 on Example 3.8 over $\mathbb{Q}$ at $n = 2$, producing a
$\mathbb{Q}$-algebra isomorphism from the 12-variable rational function field onto
$\mathbb{Q}(\mathcal{H})^{U_Q}$. -/
noncomputable def example38AlgEquivTwo :
    SectionRatFunc example38Quiver example38Selection ℚ 2 ≃ₐ[ℚ]
      ratInvariants example38Quiver ℚ 2 :=
  let _ : Finite example38Quiver.A := inferInstanceAs (Finite (Fin 4))
  freeGeneratorsAlgEquiv example38Quiver example38Selection example38_isIncidentSelection ℚ 2

/-- The 1-vertex, 1-loop quiver used to witness the boundary condition in `(\ref{Pb-sal})`
(`arXiv:2405.07254v1`, Section 3, line 437). -/
def loopErratumQuiver : Quiver where
  V := Fin 1
  A := Fin 1
  s := fun _ ↦ (0 : Fin 1)
  t := fun _ ↦ (0 : Fin 1)

/-- The unique arrow selection $\psi(0) = \alpha_1$ on `loopErratumQuiver`. -/
def loopErratumSelection : Fin 1 → Fin 1 :=
  fun _ ↦ 0

/-- `loopErratumSelection` satisfies `IsIncidentSelection`. -/
theorem loopErratum_isIncidentSelection :
    IsIncidentSelection loopErratumQuiver loopErratumSelection := by
  intro v
  dsimp only [loopErratumQuiver] at v ⊢
  fin_cases v
  decide

/-- At $n = 2$, the section $\mathcal{S}_{\alpha_1} = \mathcal{S}^-(2)$ of the 1-loop quiver has
dimension $3 > 2 = |\mathbb{D}_{\alpha_1}|$, confirming that $\mathbb{P}_{s(\alpha_1)} =
\mathbb{P}(X_{\alpha_1}, X_{\alpha_1})$ must be included when $\alpha_1 = \psi(s(\alpha_1))$ is a
loop. -/
theorem loopErratum_card_sectionCoord_two :
    let _ : Fintype loopErratumQuiver.A := inferInstanceAs (Fintype (Fin 1))
    let _ : ∀ α, DecidablePred (inSectionCoord loopErratumQuiver loopErratumSelection α) :=
      fun α p ↦ @decidableInSectionCoord loopErratumQuiver
        (inferInstanceAs (DecidableEq (Fin 1)))
        (inferInstanceAs (DecidableEq (Fin 1)))
        loopErratumSelection 2 α p
    Fintype.card (SectionCoord loopErratumQuiver loopErratumSelection 2) = 3 := by
  have hcard := @card_sectionCoord_eq_sum loopErratumQuiver
    (inferInstanceAs (DecidableEq (Fin 1)))
    (inferInstanceAs (Fintype (Fin 1)))
    (inferInstanceAs (DecidableEq (Fin 1)))
    loopErratumSelection 2
  refine (congrArg (@Fintype.card (SectionCoord loopErratumQuiver loopErratumSelection 2))
    (Subsingleton.elim _ _)).trans (hcard.trans ?_)
  dsimp only [loopErratumQuiver, loopErratumSelection]
  decide

end Examples

end Papers.arxiv_2405_07254
