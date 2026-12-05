module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "On the treewidth of
   generalized q-Kneser graphs", arXiv:2405.11584 (v1), https://arxiv.org/abs/2405.11584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Papers.arxiv_2405_11584.KleinQuadricHelpers

import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.FieldTheory.Finiteness
import Papers.arxiv_2405_11584.KleinQuadric
import Papers.arxiv_2405_11584.KleinQuadricTreewidthCases
import Papers.arxiv_2405_11584.PluckerCorrespondence
import Papers.arxiv_2405_11584.SecantPlaneExistence
import Papers.arxiv_2405_11584.TreewidthSeparators

/-!
# The Treewidth of $K_q(4, 2, 1)$

Formalizes the Section 4 and Section 1 theorem determining the exact treewidth of the generalized
$q$-Kneser graph $K_q(4, 2, 1)$ for every prime power $q \ge 2$ from Klaus Metsch, "On the
treewidth of generalized $q$-Kneser graphs" (`arXiv:2405.11584v1`), under standard Lean axioms:

1. **Klein correspondence isomorphism (`qKneserGraphFourTwoOneIsoKleinQuadric`, re-exported from
   `KleinQuadricHelpers`)**: for any `4`-dimensional vector space $V$ over a field $F$,
   $K_q(V, 2, 1)$ is isomorphic to the non-orthogonality graph `kleinQuadricGraph F` on $Q^+(5, F)$.
2. **Treewidth of `kleinQuadricGraph F` (`treewidth_kleinQuadricGraph_eq`)**: for every finite
   field $F$ of order $q$,
   $\mathrm{tw}(\mathrm{kleinQuadricGraph}\ F) = |Q^+(5, q)| - (q^2 + q + 2)$, proved via
   minimal tree decompositions with balanced separators, the $Q^+(3, q)$ grid bound, and the
   Case 1 / Case 2.1 / Case 2.2 geometric case analysis (`KleinQuadricTreewidthCases`).
3. **Treewidth of $K_q(4, 2, 1)$**: stated in general (`treewidth_qKneserGraph_four_two_one_eq`,
   `treewidth_qKneserGraph_four_two_one_eq_natCard`), for `GaloisField p n` and arbitrary prime
   powers (`treewidth_qKneserGraph_galoisField_four_two_one_eq`,
   `exists_field_treewidth_qKneserGraph_four_two_one_eq`), and for the concrete $q = 2$ instance
   (`treewidth_qKneserGraph_zmod_two_four_two_one`, yielding $\mathrm{tw}(K_2(4, 2, 1)) = 27$).

## Main declarations

* `Papers.«arxiv-2405.11584».treewidth_kleinQuadricGraph_eq`
* `Papers.«arxiv-2405.11584».treewidth_qKneserGraph_four_two_one_eq`,
  `Papers.«arxiv-2405.11584».treewidth_qKneserGraph_four_two_one_eq_natCard`
* `Papers.«arxiv-2405.11584».treewidth_qKneserGraph_galoisField_four_two_one_eq`,
  `Papers.«arxiv-2405.11584».exists_field_treewidth_qKneserGraph_four_two_one_eq`
* `Papers.«arxiv-2405.11584».treewidth_qKneserGraph_zmod_two_four_two_one`

## Source correspondence

* `main.tex`:
  - Section 1 (lines 112--114) and Section 4 Theorem (lines 369--448):
    `qKneserGraphFourTwoOneIsoKleinQuadric`, `treewidth_kleinQuadricGraph_eq`,
    `treewidth_qKneserGraph_four_two_one_eq`, `treewidth_qKneserGraph_four_two_one_eq_natCard`,
    `exists_field_treewidth_qKneserGraph_four_two_one_eq`,
    `treewidth_qKneserGraph_zmod_two_four_two_one`.
-/

public section

namespace Papers.arxiv_2405_11584

open scoped LinearAlgebra.Projectivization

section MainTheorems

/-- Treewidth of the Klein quadric non-orthogonality graph: for every finite field $F$ of order
$q = \mathrm{Nat.card}\, F$,
$\mathrm{tw}(\mathrm{kleinQuadricGraph}\ F) = |Q^+(5, q)| - (q^2 + q + 2)$. -/
theorem treewidth_kleinQuadricGraph_eq {F : Type*} [Field F] [Finite F] :
    (kleinQuadricGraph F).treewidth =
      (Projectivization.projectiveQuadric (kleinSixForm F)).ncard -
        (Nat.card F ^ 2 + Nat.card F + 2) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let q : ℕ := Fintype.card F
  have hq1 : 1 < q := Fintype.one_lt_card
  let V_G := Projectivization.projectiveQuadric (kleinSixForm F)
  let N : ℕ := V_G.ncard
  rw [Nat.card_eq_fintype_card]
  change (kleinQuadricGraph F).treewidth = N - (q ^ 2 + q + 2)
  have hN_eq : N = (q ^ 2 + 1) * (q ^ 2 + q + 1) := card_projectiveQuadric_kleinSixForm F
  have hN_natCard : Nat.card ↥V_G = N := Nat.card_coe_set_eq V_G
  have hN_ge : q ^ 2 + q + 2 ≤ N := hN_eq ▸ sq_add_add_two_le_mul_card hq1
  obtain ⟨hind_eq, htw_le⟩ := kleinQuadricGraph_indepNum_and_treewidth_le (F := F)
  change (kleinQuadricGraph F).indepNum = q ^ 2 + q + 1 at hind_eq
  change (kleinQuadricGraph F).treewidth ≤ N - (q ^ 2 + q + 2) at htw_le
  refine le_antisymm htw_le ?_
  by_contra! hlt
  have htw_bound : (kleinQuadricGraph F).treewidth + 1 + (q ^ 2 + q + 2) ≤ N := by omega
  obtain ⟨n, T, B, t₀, P, hTD, hmin, hPB, hP_card, hPbal⟩ :=
    exists_treeDecomposition_minimal_and_balanced_separator (kleinQuadricGraph F)
  set Y : Set ↥V_G := Pᶜ
  have hPY_card : P.ncard + Y.ncard = N := by
    rw [← hN_natCard]
    exact Set.ncard_add_ncard_compl P
  have hY_ge : q ^ 2 + q + 2 ≤ Y.ncard := by omega
  have hY_gt_indep : (kleinQuadricGraph F).indepNum < Y.ncard := by omega
  have hnot_indep : ¬ (kleinQuadricGraph F).IsIndepSet Y := by
    intro hY_indep
    let Yfin := (Set.toFinite Y).toFinset
    have hY_fin_indep : (kleinQuadricGraph F).IsIndepSet (Yfin : Set ↥V_G) := by
      simpa [Yfin, Set.Finite.coe_toFinset] using hY_indep
    have hcard := hY_fin_indep.card_le_indepNum
    simp only [Yfin, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset] at hcard
    omega
  have hex_adj : ∃ v₁ ∈ Y, ∃ v₂ ∈ Y, (kleinQuadricGraph F).Adj v₁ v₂ := by
    by_contra hno
    push Not at hno
    exact hnot_indep fun a ha b hb _ hab ↦ hno a ha b hb hab
  obtain ⟨v₁, hv₁Y, v₂, hv₂Y, hadj₁₂⟩ := hex_adj
  by_cases hcase1 : ∃ u₁ ∈ Y, ∃ u₂ ∈ Y, ∃ u₃ ∈ Y,
      (kleinQuadricGraph F).Adj u₁ u₂ ∧ (kleinQuadricGraph F).Adj u₁ u₃ ∧
      (kleinQuadricGraph F).Adj u₂ u₃
  · obtain ⟨u₁, hu₁Y, u₂, hu₂Y, u₃, hu₃Y, h12, h13, h23⟩ := hcase1
    exact case_one_aux hY_ge hPbal hu₁Y hu₂Y hu₃Y h12 h13 h23
  · have hno3 : ∀ u ∈ Y, ∀ v ∈ Y, ∀ w ∈ Y,
        ¬ ((kleinQuadricGraph F).Adj u v ∧ (kleinQuadricGraph F).Adj u w ∧
          (kleinQuadricGraph F).Adj v w) := fun u hu v hv w hw h ↦
      hcase1 ⟨u, hu, v, hv, w, hw, h⟩
    let C₀ : ((kleinQuadricGraph F).induce Y).ConnectedComponent :=
      ((kleinQuadricGraph F).induce Y).connectedComponentMk ⟨v₁, hv₁Y⟩
    set X : Set ↥V_G := Subtype.val '' C₀.supp
    have hX_sub : X ⊆ Y := by
      rintro _ ⟨⟨x, hx⟩, _, rfl⟩
      exact hx
    have hX_bal : 2 * X.ncard ≤ Y.ncard := by
      have hc := hPbal C₀
      rw [← C₀.ncard_supp, ← Set.ncard_image_of_injective C₀.supp Subtype.coe_injective] at hc
      exact hc
    have hv₁X : v₁ ∈ X := ⟨⟨v₁, hv₁Y⟩, rfl, rfl⟩
    have hv₂X : v₂ ∈ X := by
      have hadj_ind : ((kleinQuadricGraph F).induce Y).Adj ⟨v₁, hv₁Y⟩ ⟨v₂, hv₂Y⟩ := hadj₁₂
      exact ⟨⟨v₂, hv₂Y⟩, SimpleGraph.ConnectedComponent.eq.mpr hadj_ind.reachable.symm, rfl⟩
    have hX_Ydiff_nadj : ∀ x ∈ X, ∀ y ∈ Y \ X, ¬ (kleinQuadricGraph F).Adj x y := by
      rintro x ⟨⟨x', hx'Y⟩, hx'C, rfl⟩ y ⟨hyY, hyX⟩ hadj_xy
      apply hyX
      refine ⟨⟨y, hyY⟩, ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx'C ⊢
      have hadj_ind : ((kleinQuadricGraph F).induce Y).Adj ⟨x', hx'Y⟩ ⟨y, hyY⟩ := hadj_xy
      rw [← hx'C, SimpleGraph.ConnectedComponent.eq]
      exact hadj_ind.reachable.symm
    have hYX_gt : q + 1 < (Y \ X).ncard := by
      have hsdiff := Set.ncard_sdiff_add_ncard_of_subset hX_sub (Set.toFinite _)
      have hgt_mul := two_mul_add_one_lt_sq_add_add_two hq1
      omega
    let ℓ : Submodule F (Fin 6 → F) := v₁.1.submodule ⊔ v₂.1.submodule
    let W : Submodule F (Fin 6 → F) := kleinSixPerp F ℓ
    have hdim_ℓ : Module.finrank F ℓ = 2 := by
      have hdisj : v₁.1.submodule ⊓ v₂.1.submodule = ⊥ :=
        submodule_inf_eq_bot_of_ne (fun h ↦ hadj₁₂.ne (Subtype.ext h))
      have hgr := Submodule.finrank_sup_add_finrank_inf_eq v₁.1.submodule v₂.1.submodule
      rwa [v₁.1.finrank_submodule, v₂.1.finrank_submodule, hdisj, finrank_bot, add_zero] at hgr
    have hdim_W : Module.finrank F W = 4 := by
      have h := finrank_kleinSixPerp_add_finrank ℓ
      change Module.finrank F W + Module.finrank F ℓ = 6 at h
      omega
    have hYX_W : ∀ y ∈ Y \ X, y.1.submodule ≤ W := fun y hy ↦ by
      have hp1 : y.1.submodule ≤ kleinSixPerp F v₁.1.submodule :=
        (arePolarOrthogonal_kleinSixForm_iff_le_kleinSixPerp v₁.1 y.1).mp
          (by simpa [kleinQuadricGraph_adj] using hX_Ydiff_nadj v₁ hv₁X y hy)
      have hp2 : y.1.submodule ≤ kleinSixPerp F v₂.1.submodule :=
        (arePolarOrthogonal_kleinSixForm_iff_le_kleinSixPerp v₂.1 y.1).mp
          (by simpa [kleinQuadricGraph_adj] using hX_Ydiff_nadj v₂ hv₂X y hy)
      rw [show W = kleinSixPerp F (v₁.1.submodule ⊔ v₂.1.submodule) from rfl, kleinSixPerp_sup]
      exact le_inf hp1 hp2
    let finYX := (Set.toFinite (Y \ X)).toFinset
    let π₀ : Submodule F (Fin 6 → F) := finYX.sup fun y ↦ y.1.submodule
    have hπ₀_le_W : π₀ ≤ W := Finset.sup_le fun y hy ↦
      hYX_W y ((Set.Finite.mem_toFinset _).mp hy)
    have hdim_π₀_le : Module.finrank F π₀ ≤ 4 :=
      (Submodule.finrank_mono hπ₀_le_W).trans_eq hdim_W
    have hYX_π₀ : ∀ y ∈ Y \ X, y.1.submodule ≤ π₀ := fun y hy ↦
      Finset.le_sup (f := fun p : ↥V_G ↦ p.1.submodule) ((Set.Finite.mem_toFinset _).mpr hy)
    have hdim_π₀_ge : 3 ≤ Module.finrank F π₀ := by
      by_contra! hle2
      have h1 := ncard_le_qBinom_one_of_le hYX_π₀
      have h2 := qBinom_one_le_add_one_of_le_two (q := q) (by omega : Module.finrank F π₀ ≤ 2)
      change (Y \ X).ncard ≤ qBinom q (Module.finrank F π₀) 1 at h1
      omega
    have hX_perp_π₀ : ∀ x ∈ X, x.1.submodule ≤ kleinSixPerp F π₀ := fun x hx ↦ by
      have hπ₀_perp : π₀ ≤ kleinSixPerp F x.1.submodule := Finset.sup_le fun y hy ↦
        (arePolarOrthogonal_kleinSixForm_iff_le_kleinSixPerp x.1 y.1).mp
          (by simpa [kleinQuadricGraph_adj] using
            hX_Ydiff_nadj x hx y ((Set.Finite.mem_toFinset _).mp hy))
      have hanti := kleinSixPerp_antitone hπ₀_perp
      rwa [kleinSixPerp_kleinSixPerp] at hanti
    rcases (by omega : Module.finrank F π₀ = 4 ∨ Module.finrank F π₀ = 3) with hdim4 | hdim3
    · have hπ₀_eq_W : π₀ = W := Submodule.eq_of_le_of_finrank_eq hπ₀_le_W (by omega)
      have hX_pair : X ⊆ {v₁, v₂} := fun x hx ↦ by
        have hx_ℓ : x.1.submodule ≤ ℓ := by
          have h1 := hX_perp_π₀ x hx
          rwa [hπ₀_eq_W, show kleinSixPerp F W = ℓ from kleinSixPerp_kleinSixPerp ℓ] at h1
        exact mem_pair_of_le_sup_adj hadj₁₂ hx_ℓ
      have hno3_YX : ∀ u ∈ Y \ X, ∀ v ∈ Y \ X, ∀ w ∈ Y \ X,
          ¬ ((kleinQuadricGraph F).Adj u v ∧ (kleinQuadricGraph F).Adj u w ∧
            (kleinQuadricGraph F).Adj v w) := fun u hu v hv w hw ↦ hno3 u hu.1 v hv.1 w hw.1
      exact case_two_one_aux hadj₁₂ hY_ge hX_sub hX_pair hX_bal hPbal hYX_W hno3_YX
    · have hπ₀_gt : Fintype.card F + 1 < {p : ↥V_G | p.1.submodule ≤ π₀}.ncard :=
        hYX_gt.trans_le (Set.ncard_le_ncard hYX_π₀ (Set.toFinite _))
      obtain ⟨z, L₁, L₂, M₁, M₂, hinter, hpair_π, hpair_perp⟩ :=
        exists_secant_plane_pair_structure hadj₁₂ hπ₀_le_W hdim3 hπ₀_gt
      have hY_sub : Y ⊆ {p : ↥V_G | p.1.submodule ≤ π₀} ∪
          {p : ↥V_G | p.1.submodule ≤ kleinSixPerp F π₀} := by
        intro y hy
        by_cases hyX : y ∈ X
        · exact Or.inr (hX_perp_π₀ y hyX)
        · exact Or.inl (hYX_π₀ y ⟨hy, hyX⟩)
      have hBc_sub_Y : (B t₀)ᶜ ⊆ Y := fun _ hv hvP ↦ hv (hPB hvP)
      exact case_two_two_aux hTD.1 (fun x ↦ (hTD.2 x).2) hmin hBc_sub_Y htw_bound hY_ge
        hinter hpair_π hpair_perp hY_sub

/-- **Treewidth of $K_q(4, 2, 1)$ ($q$-binomial form)**: for any finite field $F$ of order
$q = \mathrm{Nat.card}\, F$ and any $4$-dimensional $F$-vector space $V$,
$\mathrm{tw}(K_q(V, 2, 1)) = \binom{4}{2}_q - (q^2 + q + 2)$. -/
theorem treewidth_qKneserGraph_four_two_one_eq {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (hdim : Module.finrank F V = 4) :
    (qKneserGraph F V 2 1).treewidth =
      qBinom (Nat.card F) 4 2 - (Nat.card F ^ 2 + Nat.card F + 2) := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [SimpleGraph.Iso.treewidth_eq (qKneserGraphFourTwoOneIsoKleinQuadric F V hdim),
    treewidth_kleinQuadricGraph_eq, card_projectiveQuadric_kleinSixForm,
    ← Nat.card_eq_fintype_card, ← qBinom_four_two]

/-- **Treewidth of $K_q(4, 2, 1)$ (vertex-cardinality form)**: for any finite field $F$ of order
$q = \mathrm{Nat.card}\, F$ and any $4$-dimensional $F$-vector space $V$,
$\mathrm{tw}(K_q(V, 2, 1)) = |V(K_q(V, 2, 1))| - (q^2 + q + 2)$. -/
theorem treewidth_qKneserGraph_four_two_one_eq_natCard {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (hdim : Module.finrank F V = 4) :
    (qKneserGraph F V 2 1).treewidth =
      Nat.card (Grassmann.Slice F V 2) - (Nat.card F ^ 2 + Nat.card F + 2) := by
  rw [treewidth_qKneserGraph_four_two_one_eq hdim, Grassmann.natCard_slice, hdim]

/-- **Galois-field specialization of the treewidth of $K_q(4, 2, 1)$**: for any prime $p$ and
$n \ne 0$, $\mathrm{tw}(K_{p^n}(4, 2, 1)) = \binom{4}{2}_{p^n} - ((p^n)^2 + p^n + 2)$. -/
theorem treewidth_qKneserGraph_galoisField_four_two_one_eq (p n : ℕ) [Fact p.Prime]
    (hn : n ≠ 0) :
    (qKneserGraph (GaloisField p n) (Fin 4 → GaloisField p n) 2 1).treewidth =
      qBinom (p ^ n) 4 2 - ((p ^ n) ^ 2 + p ^ n + 2) := by
  have h := treewidth_qKneserGraph_four_two_one_eq (F := GaloisField p n)
    (V := Fin 4 → GaloisField p n) (Module.finrank_fin_fun (GaloisField p n))
  rwa [GaloisField.card p n hn] at h

/-- **Prime-power treewidth theorem for $K_q(4, 2, 1)$**: for every prime power $q$, there exists a
finite field $F$ of order $q$ such that every $4$-dimensional $F$-vector space $V$ satisfies
$\mathrm{tw}(K_q(V, 2, 1)) = |V(K_q(V, 2, 1))| - (q^2 + q + 2) =
\binom{4}{2}_q - (q^2 + q + 2)$. -/
theorem exists_field_treewidth_qKneserGraph_four_two_one_eq {q : ℕ} (hq : IsPrimePow q) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = q ∧
      ∀ (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V],
        Module.finrank F V = 4 →
          (qKneserGraph F V 2 1).treewidth =
            Nat.card (Grassmann.Slice F V 2) - (q ^ 2 + q + 2) ∧
          (qKneserGraph F V 2 1).treewidth = qBinom q 4 2 - (q ^ 2 + q + 2) := by
  obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨GaloisField p n, inferInstance, inferInstance, GaloisField.card p n hn.ne',
    fun V _ _ _ hdim ↦ ?_⟩
  have h1 := treewidth_qKneserGraph_four_two_one_eq_natCard (F := GaloisField p n) (V := V) hdim
  have h2 := treewidth_qKneserGraph_four_two_one_eq (F := GaloisField p n) (V := V) hdim
  rw [GaloisField.card p n hn.ne'] at h1 h2
  exact ⟨h1, h2⟩

/-- **Concrete witness ($q = 2$)**: $\mathrm{tw}(K_2(4, 2, 1)) = 27$. -/
theorem treewidth_qKneserGraph_zmod_two_four_two_one :
    (qKneserGraph (ZMod 2) (Fin 4 → ZMod 2) 2 1).treewidth = 27 := by
  rw [treewidth_qKneserGraph_four_two_one_eq (Module.finrank_fin_fun (ZMod 2)),
    Nat.card_zmod, qBinom_two_four_two]
  decide

end MainTheorems

end Papers.arxiv_2405_11584
