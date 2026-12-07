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

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.Analysis.Fourier.DiscreteTorus
public import Papers.arxiv_2410_04948.ShiftedProduct

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Section 3 Kolountzakis–Matolcsi Non-Spectral Tile $A \subset \mathbb{Z}_6^5 \times \mathbb{Z}_q$

This module formalizes the construction and properties of the non-spectral tile
$A \subset G = G_1 \times G_2 = \mathbb{Z}_6^5 \times \mathbb{Z}_q$ recalled from `[tnos]` in
Section 3 of Kiss, Londner, Matolcsi, and Somlai, *A lonely weak tile* (`arXiv:2410.04948`,
`main.tex:212–215, 262, 301–331, 379, 383`):

1. **Carriers and Characters**:
   `GroupG1`, `GroupG2`, `GroupG`, and explicit character identifications `charG1`, `charG2`,
   `charG`, and `charGEquiv : GroupG q ≃+ AddChar (GroupG q) ℂ`.
2. **Layer Subgroups $A_\pi$ and Set $A$** (`main.tex:214–215, 262`):
   `baseVecV`, `permVecV`, `phiPerm`, `subgroupAPerm`, `permEnum`, `layerPerm`,
   `layerSubgroupA`, `kolountzakisMatolcsiA`, and `basePointA`.
3. **Tiling and Cardinality** (`main.tex:214–215, 312`):
   Common 6-element transversal `stdTransversalG1`, `card_subgroupAPerm` ($|A_\pi| = 6^4$),
   `ncard_kolountzakisMatolcsiA` ($|A| = 6^4 q$), `isTile_kolountzakisMatolcsiA`, and
   `pdTilesWeakly_kolountzakisMatolcsiA`.
4. **Equation (8) (`\label{eq7}`) and Inner Subgroup Fourier Sums** (`main.tex:301–331`):
   `fourierTransform_kolountzakisMatolcsiA`, `sum_charG1_subgroupAPerm`, and the three-case
   classification of inner sums in terms of `nonRootSetE`.
5. **Non-Spectrality of $A$ in $G$** (`main.tex:215, 379, 383`):
   Cyclotomic non-vanishing on `nonRootSetE` for prime $q \ge 120$, the two 6-clique combinatorial
   obstruction `ncard_lt_of_pairwise_not_mem_nonRootSetE` ($|U| < 6^4$),
   `ncard_le_of_isPairwiseOrthogonalOn_kolountzakisMatolcsiA`, and
   `not_isSpectral_kolountzakisMatolcsiA`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2410_04948

/-! ### 1. Carriers and Characters of $G_1 = \mathbb{Z}_6^5$, $G_2 = \mathbb{Z}_q$, and $G$ -/

/-- The first factor group $G_1 = \mathbb{Z}_6^5$ (`main.tex:212`). -/
abbrev GroupG1 : Type := Fin 5 → ZMod 6

/-- The second factor group $G_2 = \mathbb{Z}_q$ (`main.tex:212`). -/
abbrev GroupG2 (q : ℕ) : Type := ZMod q

/-- The product group $G = G_1 \times G_2 = \mathbb{Z}_6^5 \times \mathbb{Z}_q$
(`main.tex:212`). -/
abbrev GroupG (q : ℕ) : Type := GroupG1 × GroupG2 q

/-- Standard frequency-indexed additive character on $G_1 = \mathbb{Z}_6^5$. -/
noncomputable def charG1 (γ₁ : GroupG1) : AddChar GroupG1 ℂ :=
  ZMod.piAddChar 6 γ₁

theorem charG1_def (γ₁ : GroupG1) : charG1 γ₁ = ZMod.piAddChar 6 γ₁ := by rfl

@[simp]
theorem charG1_apply (γ₁ u₁ : GroupG1) : charG1 γ₁ u₁ = ZMod.stdAddChar (γ₁ ⬝ᵥ u₁) :=
  ZMod.piAddChar_apply 6 γ₁ u₁

@[simp]
theorem charG1_zero : charG1 0 = 0 := ZMod.piAddChar_zero_left 6

theorem charG1_add (γ₁ γ₁' : GroupG1) : charG1 (γ₁ + γ₁') = charG1 γ₁ + charG1 γ₁' :=
  ZMod.piAddChar_add_left 6 γ₁ γ₁'

theorem charG1_neg (γ₁ : GroupG1) : charG1 (-γ₁) = -charG1 γ₁ :=
  ZMod.piAddChar_neg_left 6 γ₁

theorem charG1_injective : Function.Injective charG1 := ZMod.piAddChar_injective 6

/-- Standard frequency-indexed additive character on $G_2 = \mathbb{Z}_q$. -/
noncomputable def charG2 (q : ℕ) [NeZero q] (γ₂ : GroupG2 q) : AddChar (GroupG2 q) ℂ :=
  ZMod.stdAddCharHom γ₂

theorem charG2_def (q : ℕ) [NeZero q] (γ₂ : GroupG2 q) :
    charG2 q γ₂ = ZMod.stdAddCharHom γ₂ := by rfl

@[simp]
theorem charG2_apply (q : ℕ) [NeZero q] (γ₂ u₂ : GroupG2 q) :
    charG2 q γ₂ u₂ = ZMod.stdAddChar (u₂ * γ₂) :=
  ZMod.stdAddCharHom_apply γ₂ u₂

@[simp]
theorem charG2_zero (q : ℕ) [NeZero q] : charG2 q 0 = 0 := ZMod.stdAddCharHom_zero

theorem charG2_add (q : ℕ) [NeZero q] (γ₂ γ₂' : GroupG2 q) :
    charG2 q (γ₂ + γ₂') = charG2 q γ₂ + charG2 q γ₂' :=
  ZMod.stdAddCharHom_add γ₂ γ₂'

theorem charG2_neg (q : ℕ) [NeZero q] (γ₂ : GroupG2 q) :
    charG2 q (-γ₂) = -charG2 q γ₂ :=
  ZMod.stdAddCharHom_neg γ₂

theorem charG2_injective (q : ℕ) [NeZero q] : Function.Injective (charG2 q) :=
  ZMod.stdAddCharHom_injective

/-- Standard frequency-indexed additive character on $G = \mathbb{Z}_6^5 \times \mathbb{Z}_q$. -/
noncomputable def charG (q : ℕ) [NeZero q] (γ₁ : GroupG1) (γ₂ : GroupG2 q) :
    AddChar (GroupG q) ℂ :=
  prodAddChar (charG1 γ₁) (charG2 q γ₂)

theorem charG_def (q : ℕ) [NeZero q] (γ₁ : GroupG1) (γ₂ : GroupG2 q) :
    charG q γ₁ γ₂ = prodAddChar (charG1 γ₁) (charG2 q γ₂) := by rfl

@[simp]
theorem charG_apply (q : ℕ) [NeZero q] (γ₁ : GroupG1) (γ₂ : GroupG2 q) (u : GroupG q) :
    charG q γ₁ γ₂ u = charG1 γ₁ u.1 * charG2 q γ₂ u.2 :=
  prodAddChar_apply (charG1 γ₁) (charG2 q γ₂) u

@[simp]
theorem charG_zero (q : ℕ) [NeZero q] : charG q 0 0 = 0 := by
  ext ⟨u₁, u₂⟩
  simp

theorem charG_add (q : ℕ) [NeZero q] (γ₁ γ₁' : GroupG1) (γ₂ γ₂' : GroupG2 q) :
    charG q (γ₁ + γ₁') (γ₂ + γ₂') = charG q γ₁ γ₂ + charG q γ₁' γ₂' := by
  ext ⟨u₁, u₂⟩
  simp only [charG_apply, charG1_add, charG2_add, AddChar.add_apply]
  ring

theorem charG_neg (q : ℕ) [NeZero q] (γ₁ : GroupG1) (γ₂ : GroupG2 q) :
    charG q (-γ₁) (-γ₂) = -charG q γ₁ γ₂ := by
  ext ⟨u₁, u₂⟩
  simp only [charG_apply, charG1_neg, charG2_neg, AddChar.neg_apply,
    AddChar.map_neg_eq_inv, mul_inv]

theorem charG_sub (q : ℕ) [NeZero q] (γ₁ γ₁' : GroupG1) (γ₂ γ₂' : GroupG2 q) :
    charG q (γ₁ - γ₁') (γ₂ - γ₂') = charG q γ₁ γ₂ - charG q γ₁' γ₂' := by
  rw [sub_eq_add_neg, sub_eq_add_neg, charG_add, charG_neg, ← sub_eq_add_neg]

/-- Canonical Pontryagin self-duality isomorphism $G \simeq+ \hat{G}$. -/
noncomputable def charGEquiv (q : ℕ) [NeZero q] : GroupG q ≃+ AddChar (GroupG q) ℂ where
  toFun g := charG q g.1 g.2
  invFun ψ :=
    ((ZMod.piAddCharEquiv (Fin 5) 6).symm (fstAddChar ψ),
      (ZMod.stdAddCharEquiv q).symm (sndAddChar ψ))
  left_inv := fun ⟨γ₁, γ₂⟩ ↦ by
    have h1 : fstAddChar (charG q γ₁ γ₂) = charG1 γ₁ := by
      ext x; simp
    have h2 : sndAddChar (charG q γ₁ γ₂) = charG2 q γ₂ := by
      ext y; simp
    ext
    · simp [h1, charG1]
    · simp [h2, charG2]
  right_inv ψ := by
    ext ⟨u₁, u₂⟩
    have hsplit : (u₁, u₂) = (u₁, 0) + (0, u₂) := by ext <;> simp
    rw [charG_apply, charG1, ZMod.piAddChar_piAddCharEquiv_symm, charG2,
      ZMod.stdAddCharHom_stdAddCharEquiv_symm, fstAddChar_apply, sndAddChar_apply,
      ← AddChar.map_add_eq_mul, ← hsplit]
  map_add' := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ charG_add q a₁ b₁ a₂ b₂

theorem charGEquiv_def (q : ℕ) [NeZero q] :
    (charGEquiv q : GroupG q → AddChar (GroupG q) ℂ) = fun g ↦ charG q g.1 g.2 := by rfl

@[simp]
theorem charGEquiv_apply (q : ℕ) [NeZero q] (g : GroupG q) :
    charGEquiv q g = charG q g.1 g.2 := by rfl

theorem charG_injective (q : ℕ) [NeZero q] :
    Function.Injective (fun g : GroupG q ↦ charG q g.1 g.2) :=
  (charGEquiv q).injective

theorem charG_surjective (q : ℕ) [NeZero q] :
    Function.Surjective (fun g : GroupG q ↦ charG q g.1 g.2) :=
  (charGEquiv q).surjective

/-! ### 2. Subgroups $A_\pi \le \mathbb{Z}_6^5$ and Layer Construction of $A$ -/

/-- The base vector $v = (1, 2, 3, 4, 5) \in \mathbb{Z}_6^5$ (`main.tex:214`). -/
def baseVecV : GroupG1 := ![1, 2, 3, 4, 5]

/-- The permuted vector $\pi(v) \in \mathbb{Z}_6^5$ for $\pi \in S_5$ (`main.tex:214`). -/
def permVecV (π : Equiv.Perm (Fin 5)) : GroupG1 := fun i ↦ baseVecV (π i)

theorem permVecV_def (π : Equiv.Perm (Fin 5)) :
    permVecV π = fun i ↦ baseVecV (π i) := by rfl

@[simp]
theorem permVecV_apply (π : Equiv.Perm (Fin 5)) (i : Fin 5) :
    permVecV π i = baseVecV (π i) := by rfl

/-- The dot-product homomorphism $\phi_\pi(x) = \langle \pi(v), x \rangle \in \mathbb{Z}_6$
(`main.tex:214`). -/
def phiPerm (π : Equiv.Perm (Fin 5)) : GroupG1 →+ ZMod 6 where
  toFun x := ∑ i : Fin 5, permVecV π i * x i
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

@[simp]
theorem phiPerm_apply (π : Equiv.Perm (Fin 5)) (x : GroupG1) :
    phiPerm π x = ∑ i : Fin 5, permVecV π i * x i := by rfl

theorem phiPerm_eq_dotProduct (π : Equiv.Perm (Fin 5)) (x : GroupG1) :
    phiPerm π x = permVecV π ⬝ᵥ x := by rfl

/-- The subgroup $A_\pi = \ker \phi_\pi \le \mathbb{Z}_6^5$ (`main.tex:214`). -/
def subgroupAPerm (π : Equiv.Perm (Fin 5)) : AddSubgroup GroupG1 :=
  (phiPerm π).ker

@[simp]
theorem mem_subgroupAPerm_iff (π : Equiv.Perm (Fin 5)) (x : GroupG1) :
    x ∈ subgroupAPerm π ↔ phiPerm π x = 0 := by rfl

/-- Fixed enumeration of $S_5$ by $\mathrm{Fin}\ 120$ (`main.tex:214`). -/
noncomputable def permEnum : Fin 120 ≃ Equiv.Perm (Fin 5) :=
  (Fintype.equivFinOfCardEq (by decide : Fintype.card (Equiv.Perm (Fin 5)) = 120)).symm

/-- Layer permutation $\pi_k \in S_5$ for $k \in \mathbb{N}$, repeating $\pi_0$ for $k \ge 120$
(`main.tex:214`). -/
noncomputable def layerPerm (k : ℕ) : Equiv.Perm (Fin 5) :=
  if h : k < 120 then permEnum ⟨k, h⟩ else permEnum ⟨0, by decide⟩

theorem layerPerm_of_lt {k : ℕ} (hk : k < 120) : layerPerm k = permEnum ⟨k, hk⟩ := by
  simp [layerPerm, hk]

theorem layerPerm_of_ge {k : ℕ} (hk : 120 ≤ k) : layerPerm k = permEnum ⟨0, by decide⟩ := by
  have hnot : ¬ k < 120 := not_lt.mpr hk
  simp [layerPerm, hnot]

/-- Layer subgroup $A_k = A_{\pi_k} \le \mathbb{Z}_6^5$ (`main.tex:214`). -/
noncomputable def layerSubgroupA (k : ℕ) : AddSubgroup GroupG1 :=
  subgroupAPerm (layerPerm k)

theorem layerSubgroupA_def (k : ℕ) : layerSubgroupA k = subgroupAPerm (layerPerm k) := by rfl

/-- The Kolountzakis–Matolcsi set $A = \bigcup_{k=0}^{q-1} (A_k \times \{k\}) \subseteq G$
(`main.tex:214–215`). -/
def kolountzakisMatolcsiA (q : ℕ) : Set (GroupG q) :=
  {g : GroupG q | g.1 ∈ layerSubgroupA g.2.val}

theorem kolountzakisMatolcsiA_def (q : ℕ) :
    kolountzakisMatolcsiA q = {g : GroupG q | g.1 ∈ layerSubgroupA g.2.val} := by rfl

@[simp]
theorem mem_kolountzakisMatolcsiA_iff (q : ℕ) (g : GroupG q) :
    g ∈ kolountzakisMatolcsiA q ↔ g.1 ∈ layerSubgroupA g.2.val := by rfl

/-- Base point $a_k = (0_{G_1}, k) \in A$ on layer $k \in \mathbb{Z}_q$ (`main.tex:262`). -/
def basePointA (q : ℕ) (k : GroupG2 q) : GroupG q := (0, k)

theorem basePointA_def (q : ℕ) (k : GroupG2 q) : basePointA q k = (0, k) := by rfl

theorem basePointA_mem_kolountzakisMatolcsiA (q : ℕ) (k : GroupG2 q) :
    basePointA q k ∈ kolountzakisMatolcsiA q :=
  (layerSubgroupA k.val).zero_mem

theorem nonempty_kolountzakisMatolcsiA (q : ℕ) : (kolountzakisMatolcsiA q).Nonempty :=
  ⟨basePointA q 0, basePointA_mem_kolountzakisMatolcsiA q 0⟩

/-! ### 3. Common Transversal, Tiling of $G$ by $A$, and Cardinalities -/

/-- The common 6-element transversal $C = \{0, e_0, e_1, e_2, e_3, e_4\} \subseteq \mathbb{Z}_6^5$
for all subgroups $A_\pi$. -/
def stdTransversalG1 : Set GroupG1 :=
  {0} ∪ Set.range (fun i : Fin 5 ↦ Pi.single i (1 : ZMod 6))

theorem stdTransversalG1_def :
    stdTransversalG1 = {0} ∪ Set.range (fun i : Fin 5 ↦ Pi.single i (1 : ZMod 6)) := by rfl

private theorem baseVecV_ne_zero (i : Fin 5) : baseVecV i ≠ 0 := by
  fin_cases i <;> decide

private theorem baseVecV_injective : Function.Injective baseVecV := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

private theorem baseVecV_surj_nonzero (r : ZMod 6) (hr : r ≠ 0) :
    ∃ j : Fin 5, baseVecV j = r := by
  fin_cases r
  · exact (hr rfl).elim
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩

private theorem phiPerm_single (π : Equiv.Perm (Fin 5)) (i : Fin 5) :
    phiPerm π (Pi.single i (1 : ZMod 6)) = baseVecV (π i) := by
  rw [phiPerm_apply, Finset.sum_eq_single i]
  · simp [Pi.single_eq_same]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro habs; exact (habs (Finset.mem_univ i)).elim

/-- For every $\pi \in S_5$, $\phi_\pi$ maps `stdTransversalG1` bijectively onto $\mathbb{Z}_6$. -/
theorem bijOn_phiPerm_stdTransversalG1 (π : Equiv.Perm (Fin 5)) :
    Set.BijOn (phiPerm π) stdTransversalG1 Set.univ := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases hx with rfl | ⟨i, rfl⟩ <;> rcases hy with rfl | ⟨j, rfl⟩
    · rfl
    · rw [map_zero, phiPerm_single] at hxy
      exact (baseVecV_ne_zero (π j) hxy.symm).elim
    · rw [map_zero, phiPerm_single] at hxy
      exact (baseVecV_ne_zero (π i) hxy).elim
    · rw [phiPerm_single, phiPerm_single] at hxy
      rw [π.injective (baseVecV_injective hxy)]
  · intro r _
    by_cases hr : r = 0
    · exact ⟨0, Or.inl rfl, by rw [map_zero, hr]⟩
    · obtain ⟨j, hj⟩ := baseVecV_surj_nonzero r hr
      refine ⟨Pi.single (π.symm j) (1 : ZMod 6), Or.inr ⟨π.symm j, rfl⟩, ?_⟩
      rw [phiPerm_single, π.apply_symm_apply, hj]

theorem ncard_stdTransversalG1 : stdTransversalG1.ncard = 6 := by
  have h := (bijOn_phiPerm_stdTransversalG1 1).ncard_eq
  simpa using h

/-- Every $A_\pi$ tiles $\mathbb{Z}_6^5$ with the common transversal `stdTransversalG1`. -/
theorem isTileWith_subgroupAPerm_stdTransversalG1 (π : Equiv.Perm (Fin 5)) :
    IsTileWith (subgroupAPerm π : Set GroupG1) stdTransversalG1 := by
  rw [isTileWith_iff_unique_translate]
  refine ⟨⟨0, (subgroupAPerm π).zero_mem⟩, fun x ↦ ?_⟩
  have hbij := bijOn_phiPerm_stdTransversalG1 π
  obtain ⟨c, hc, hcx⟩ := hbij.surjOn (Set.mem_univ (phiPerm π x))
  refine ⟨c, ⟨hc, ?_⟩, ?_⟩
  · change phiPerm π (x - c) = 0
    rw [map_sub, hcx, sub_self]
  · rintro c' ⟨hc', hmem'⟩
    have hEq : phiPerm π c' = phiPerm π c := by
      have h0 : phiPerm π (x - c') = 0 := hmem'
      rw [map_sub, sub_eq_zero] at h0
      exact h0.symm.trans hcx.symm
    exact hbij.injOn hc' hc hEq

/-- Every subgroup $A_\pi \le \mathbb{Z}_6^5$ has cardinality $6^4$ (`main.tex:312`). -/
theorem ncard_subgroupAPerm (π : Equiv.Perm (Fin 5)) :
    (subgroupAPerm π : Set GroupG1).ncard = 6 ^ 4 := by
  have hmul := (isTileWith_subgroupAPerm_stdTransversalG1 π).ncard_mul_ncard
  rw [ncard_stdTransversalG1] at hmul
  have hcard : Fintype.card GroupG1 = 6 ^ 5 := by simp [GroupG1]
  rw [hcard] at hmul
  omega

theorem card_subgroupAPerm (π : Equiv.Perm (Fin 5)) :
    Nat.card (subgroupAPerm π) = 6 ^ 4 :=
  (Nat.card_coe_set_eq (subgroupAPerm π : Set GroupG1)).trans (ncard_subgroupAPerm π)

/-- $A$ tiles $G = \mathbb{Z}_6^5 \times \mathbb{Z}_q$ with translation set
`stdTransversalG1 ×ˢ {0}` (`main.tex:215`). -/
theorem isTileWith_kolountzakisMatolcsiA (q : ℕ) [NeZero q] :
    IsTileWith (kolountzakisMatolcsiA q) (stdTransversalG1 ×ˢ ({0} : Set (GroupG2 q))) := by
  rw [isTileWith_iff_unique_translate]
  refine ⟨nonempty_kolountzakisMatolcsiA q, fun ⟨x, y⟩ ↦ ?_⟩
  have htile := (isTileWith_iff_unique_translate _ _).mp
    (isTileWith_subgroupAPerm_stdTransversalG1 (layerPerm y.val))
  obtain ⟨c, ⟨hc, hxc⟩, huniq⟩ := htile.2 x
  refine ⟨(c, 0), ⟨⟨hc, rfl⟩, ?_⟩, ?_⟩
  · simpa [kolountzakisMatolcsiA, layerSubgroupA] using hxc
  · rintro ⟨c', y'⟩ ⟨⟨hc', hy'⟩, hmem'⟩
    simp only [Set.mem_singleton_iff] at hy'
    subst hy'
    have hxc' : x - c' ∈ subgroupAPerm (layerPerm y.val) := by
      simpa [kolountzakisMatolcsiA, layerSubgroupA] using hmem'
    exact Prod.ext (huniq c' ⟨hc', hxc'⟩) rfl

theorem isTile_kolountzakisMatolcsiA (q : ℕ) [NeZero q] :
    IsTile (kolountzakisMatolcsiA q) :=
  (isTile_iff _).mpr
    ⟨stdTransversalG1 ×ˢ ({0} : Set (GroupG2 q)), isTileWith_kolountzakisMatolcsiA q⟩

theorem pdTilesWeakly_kolountzakisMatolcsiA (q : ℕ) [NeZero q] :
    PdTilesWeakly (kolountzakisMatolcsiA q) :=
  (isTile_kolountzakisMatolcsiA q).pdTilesWeakly

/-- Cardinality $|A| = 6^4 q$ (`main.tex:214, 356`). -/
theorem ncard_kolountzakisMatolcsiA (q : ℕ) [NeZero q] :
    (kolountzakisMatolcsiA q).ncard = 6 ^ 4 * q := by
  have hmul := (isTileWith_kolountzakisMatolcsiA q).ncard_mul_ncard
  rw [Set.ncard_prod, ncard_stdTransversalG1, Set.ncard_singleton, mul_one] at hmul
  have hcard : Fintype.card (GroupG q) = 6 ^ 5 * q := by
    simp [GroupG, GroupG1, GroupG2]
  rw [hcard] at hmul
  have : 6 ^ 5 * q = (6 ^ 4 * q) * 6 := by ring
  omega

/-! ### 4. Equation (7) and Inner Subgroup Fourier Sums -/

/-- The set $E = \{c \cdot \pi(1, 2, 3, 4, 5) \mid c \in \mathbb{Z}_6 \setminus \{0\},
\ \pi \in S_5\} \subseteq \mathbb{Z}_6^5$ of nonzero vectors lying in some dual line $A_\pi^\perp$
(`main.tex:330`). -/
def nonRootSetE : Set GroupG1 :=
  {γ₁ : GroupG1 | ∃ (c : ZMod 6) (π : Equiv.Perm (Fin 5)), c ≠ 0 ∧ γ₁ = c • permVecV π}

theorem nonRootSetE_def :
    nonRootSetE =
      {γ₁ : GroupG1 | ∃ (c : ZMod 6) (π : Equiv.Perm (Fin 5)), c ≠ 0 ∧ γ₁ = c • permVecV π} := by
  rfl

@[simp]
theorem mem_nonRootSetE_iff (γ₁ : GroupG1) :
    γ₁ ∈ nonRootSetE ↔
      ∃ (c : ZMod 6) (π : Equiv.Perm (Fin 5)), c ≠ 0 ∧ γ₁ = c • permVecV π := by
  rfl

/-- **Equation (8)** (`\label{eq7}`, `main.tex:304`): Layer decomposition of $\hat{1}_A$. -/
theorem fourierTransform_kolountzakisMatolcsiA (q : ℕ) [NeZero q]
    [∀ k : ℕ, DecidablePred (· ∈ layerSubgroupA k)] (γ₁ : GroupG1) (γ₂ : GroupG2 q) :
    fourierTransform (setIndicator (kolountzakisMatolcsiA q)) (charG q γ₁ γ₂) =
      ∑ u₂ : ZMod q, charG2 q γ₂ u₂ *
        ∑ u₁ : GroupG1 with u₁ ∈ layerSubgroupA u₂.val, charG1 γ₁ u₁ := by
  rw [fourierTransform_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
  by_cases hmem : u₁ ∈ layerSubgroupA u₂.val
  · simp only [hmem, ↓reduceIte, setIndicator_apply, mem_kolountzakisMatolcsiA_iff,
      Set.indicator_of_mem, Pi.one_apply, one_mul, charG_apply, mul_comm]
  · have hnot : (u₁, u₂) ∉ kolountzakisMatolcsiA q := hmem
    simp only [hmem, ↓reduceIte, setIndicator_apply, Set.indicator_of_notMem hnot, zero_mul]

private theorem smul_permVecV_injective (π : Equiv.Perm (Fin 5)) :
    Function.Injective (fun c : ZMod 6 ↦ c • permVecV π) := by
  intro c₁ c₂ h
  have h0 := congr_fun h (π.symm 0)
  simp only [Pi.smul_apply, smul_eq_mul, permVecV_apply, Equiv.apply_symm_apply] at h0
  have hb0 : baseVecV 0 = 1 := rfl
  simpa [hb0] using h0

private theorem charG1_mem_orthogonalAnnihilator_iff (π : Equiv.Perm (Fin 5)) (γ₁ : GroupG1) :
    charG1 γ₁ ∈ (subgroupAPerm π).orthogonalAnnihilator ↔
      ∃ c : ZMod 6, γ₁ = c • permVecV π := by
  classical
  let line : Finset (AddChar GroupG1 ℂ) :=
    Finset.univ.image fun c : ZMod 6 ↦ charG1 (c • permVecV π)
  let ann : Finset (AddChar GroupG1 ℂ) :=
    (subgroupAPerm π).orthogonalAnnihilator.carrier.toFinset
  have hsub : line ⊆ ann := by
    intro χ hχ
    rcases Finset.mem_image.mp hχ with ⟨c, _, rfl⟩
    rw [Set.mem_toFinset]
    change charG1 (c • permVecV π) ∈ (subgroupAPerm π).orthogonalAnnihilator
    rw [AddSubgroup.mem_orthogonalAnnihilator_iff]
    intro u₁ hu₁
    have hdot : (c • permVecV π) ⬝ᵥ u₁ = 0 := by
      rw [smul_dotProduct, smul_eq_mul, ← phiPerm_eq_dotProduct, hu₁, mul_zero]
    rw [charG1_apply, hdot, AddChar.map_zero_eq_one]
  have hline_card : line.card = 6 := by
    have hinj : Function.Injective (fun c : ZMod 6 ↦ charG1 (c • permVecV π)) :=
      fun c₁ c₂ h ↦ smul_permVecV_injective π (charG1_injective h)
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hann_card : ann.card = 6 := by
    have hmul := AddSubgroup.card_mul_card_orthogonalAnnihilator (subgroupAPerm π)
    rw [card_subgroupAPerm π] at hmul
    have hG1 : Fintype.card GroupG1 = 6 ^ 5 := by simp [GroupG1]
    rw [hG1] at hmul
    have hnat : Nat.card (subgroupAPerm π).orthogonalAnnihilator = 6 := by omega
    rwa [Set.toFinset_card, ← Nat.card_eq_fintype_card]
  have heq : line = ann := Finset.eq_of_subset_of_card_le hsub (by omega)
  constructor
  · intro hmem
    have hmem' : charG1 γ₁ ∈ line := by
      rw [heq, Set.mem_toFinset]
      exact hmem
    rcases Finset.mem_image.mp hmem' with ⟨c, _, hc⟩
    exact ⟨c, (charG1_injective hc).symm⟩
  · rintro ⟨c, rfl⟩
    have hmem' : charG1 (c • permVecV π) ∈ ann :=
      hsub (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩)
    exact Set.mem_toFinset.mp hmem'

/-- Exact evaluation of the inner subgroup character sum over $A_\pi$ (`main.tex:312`). -/
theorem sum_charG1_subgroupAPerm (π : Equiv.Perm (Fin 5)) (γ₁ : GroupG1)
    [DecidablePred (· ∈ subgroupAPerm π)] [Decidable (∃ c : ZMod 6, γ₁ = c • permVecV π)] :
    (∑ u₁ : GroupG1 with u₁ ∈ subgroupAPerm π, charG1 γ₁ u₁) =
      if ∃ c : ZMod 6, γ₁ = c • permVecV π then (6 ^ 4 : ℂ) else 0 := by
  have h1 :
      (∑ u₁ : GroupG1 with u₁ ∈ subgroupAPerm π, charG1 γ₁ u₁) =
        fourierTransform (setIndicator (subgroupAPerm π : Set GroupG1)) (charG1 γ₁) := by
    rw [fourierTransform_setIndicator_apply]
    rfl
  rw [h1, fourierTransform_eq_dft_neg, setIndicator_def, AddChar.dft_indicator_subgroup_apply,
    card_subgroupAPerm π]
  push_cast
  have hmem : -charG1 γ₁ ∈ (subgroupAPerm π).orthogonalAnnihilator ↔
      ∃ c : ZMod 6, γ₁ = c • permVecV π := by
    rw [AddSubgroup.neg_mem_iff, charG1_mem_orthogonalAnnihilator_iff]
  by_cases hc : ∃ c : ZMod 6, γ₁ = c • permVecV π
  · simp only [hc, ↓reduceIte]
    have hmem' :
        -charG1 γ₁ ∈ ((subgroupAPerm π).orthogonalAnnihilator : Set (AddChar GroupG1 ℂ)) :=
      hmem.mpr hc
    rw [Set.indicator_of_mem hmem', Pi.one_apply, mul_one]
    norm_num
  · simp only [hc, ↓reduceIte]
    have hmem' :
        -charG1 γ₁ ∉ ((subgroupAPerm π).orthogonalAnnihilator : Set (AddChar GroupG1 ℂ)) :=
      fun h ↦ hc (hmem.mp h)
    rw [Set.indicator_of_notMem hmem', mul_zero]

/-- Case 1 (`main.tex:322`): If $\gamma_1 \ne 0$ and $\gamma_1 \notin E$, every inner sum is $0$. -/
theorem sum_charG1_layerSubgroupA_eq_zero_of_not_mem {γ₁ : GroupG1}
    (h0 : γ₁ ≠ 0) (hE : γ₁ ∉ nonRootSetE) (k : ℕ) [DecidablePred (· ∈ layerSubgroupA k)] :
    (∑ u₁ : GroupG1 with u₁ ∈ layerSubgroupA k, charG1 γ₁ u₁) = 0 := by
  classical
  have heq :
      (∑ u₁ : GroupG1 with u₁ ∈ layerSubgroupA k, charG1 γ₁ u₁) =
        ∑ u₁ : GroupG1 with u₁ ∈ subgroupAPerm (layerPerm k), charG1 γ₁ u₁ := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u₁; simp [layerSubgroupA_def]
  rw [heq, sum_charG1_subgroupAPerm]
  have hnot : ¬ ∃ c : ZMod 6, γ₁ = c • permVecV (layerPerm k) := by
    rintro ⟨c, hc⟩
    by_cases hc0 : c = 0
    · subst hc0; exact h0 (by simpa using hc)
    · exact hE ⟨c, layerPerm k, hc0, hc⟩
  simp [hnot]

/-- Case 2 (`main.tex:326`): If $\gamma_1 = 0$, every inner sum is $6^4$. -/
theorem sum_charG1_layerSubgroupA_zero (k : ℕ) [DecidablePred (· ∈ layerSubgroupA k)] :
    (∑ u₁ : GroupG1 with u₁ ∈ layerSubgroupA k, charG1 0 u₁) = (6 ^ 4 : ℂ) := by
  classical
  have heq :
      (∑ u₁ : GroupG1 with u₁ ∈ layerSubgroupA k, charG1 0 u₁) =
        ∑ u₁ : GroupG1 with u₁ ∈ subgroupAPerm (layerPerm k), charG1 0 u₁ := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u₁; simp [layerSubgroupA_def]
  rw [heq, sum_charG1_subgroupAPerm]
  have hex : ∃ c : ZMod 6, (0 : GroupG1) = c • permVecV (layerPerm k) := ⟨0, by simp⟩
  simp [hex]

/-- Case 3 (`main.tex:330, 343`): If $\gamma_1 \in E$ and $q \ge 120$, then there exist layers
$u_2^{(1)}, u_2^{(2)} \in \mathbb{Z}_q$ at which the inner sums equal $0$ and $6^4$ respectively. -/
theorem exists_layer_innerSum_zero_and_pos_of_mem_nonRootSetE {q : ℕ}
    (hq : 120 ≤ q) {γ₁ : GroupG1} (hγ₁ : γ₁ ∈ nonRootSetE)
    [∀ k : ℕ, DecidablePred (· ∈ layerSubgroupA k)] :
    (∃ u₂₁ : GroupG2 q, (∑ u₁ : GroupG1 with u₁ ∈ layerSubgroupA u₂₁.val, charG1 γ₁ u₁) = 0) ∧
      (∃ u₂₂ : GroupG2 q,
        (∑ u₁ : GroupG1 with u₁ ∈ layerSubgroupA u₂₂.val, charG1 γ₁ u₁) = (6 ^ 4 : ℂ)) := by
  classical
  rcases hγ₁ with ⟨c, π, hc, rfl⟩
  have hlayer (σ : Equiv.Perm (Fin 5)) :
      ∃ u₂ : GroupG2 q, layerPerm u₂.val = σ := by
    let idx : Fin 120 := permEnum.symm σ
    refine ⟨(idx.val : ZMod q), ?_⟩
    have hval : ((idx.val : ZMod q).val) = idx.val :=
      ZMod.val_natCast_of_lt (lt_of_lt_of_le idx.isLt hq)
    rw [hval, layerPerm_of_lt idx.isLt]
    exact permEnum.apply_symm_apply σ
  constructor
  · let π' : Equiv.Perm (Fin 5) := Equiv.swap (0 : Fin 5) 1 * π
    obtain ⟨u₂₁, hu₂₁⟩ := hlayer π'
    refine ⟨u₂₁, ?_⟩
    have heq :
        (∑ u₁ : GroupG1 with u₁ ∈ layerSubgroupA u₂₁.val, charG1 (c • permVecV π) u₁) =
          ∑ u₁ : GroupG1 with u₁ ∈ subgroupAPerm π', charG1 (c • permVecV π) u₁ := by
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u₁; simp [layerSubgroupA_def, hu₂₁]
    rw [heq, sum_charG1_subgroupAPerm]
    have hnot : ¬ ∃ d : ZMod 6, c • permVecV π = d • permVecV π' := by
      rintro ⟨d, hd⟩
      have h4 := congr_fun hd (π.symm 4)
      simp only [Pi.smul_apply, smul_eq_mul, permVecV_apply, π', Equiv.Perm.mul_apply,
        Equiv.apply_symm_apply] at h4
      have hswap4 : Equiv.swap (0 : Fin 5) 1 4 = 4 := by decide
      rw [hswap4] at h4
      have hb4 : baseVecV 4 = 5 := rfl
      rw [hb4] at h4
      have hcd : c = d := by
        have h5 : (5 : ZMod 6) * 5 = 1 := by decide
        calc
          c = (c * 5) * 5 := by rw [mul_assoc, h5, mul_one]
          _ = (d * 5) * 5 := by rw [h4]
          _ = d := by rw [mul_assoc, h5, mul_one]
      have h0 := congr_fun hd (π.symm 0)
      simp only [Pi.smul_apply, smul_eq_mul, permVecV_apply, π', Equiv.Perm.mul_apply,
        Equiv.apply_symm_apply, hcd] at h0
      have hswap0 : Equiv.swap (0 : Fin 5) 1 0 = 1 := by decide
      rw [hswap0] at h0
      have hb0 : baseVecV 0 = 1 := rfl
      have hb1 : baseVecV 1 = 2 := rfl
      rw [hb0, hb1] at h0
      have hd0 : d = 0 := by
        calc
          d = d * 2 - d * 1 := by ring
          _ = d * 1 - d * 1 := by rw [← h0]
          _ = 0 := sub_self _
      exact hc (hcd.trans hd0)
    simp [hnot]
  · obtain ⟨u₂₂, hu₂₂⟩ := hlayer π
    refine ⟨u₂₂, ?_⟩
    have heq :
        (∑ u₁ : GroupG1 with u₁ ∈ layerSubgroupA u₂₂.val, charG1 (c • permVecV π) u₁) =
          ∑ u₁ : GroupG1 with u₁ ∈ subgroupAPerm π, charG1 (c • permVecV π) u₁ := by
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u₁; simp [layerSubgroupA_def, hu₂₂]
    rw [heq, sum_charG1_subgroupAPerm]
    have hex : ∃ d : ZMod 6, c • permVecV π = d • permVecV π := ⟨c, rfl⟩
    simp [hex]

/-! ### 5. Cyclotomic Non-Vanishing and Non-Spectrality of $A$ in $G$ -/

private theorem isPrimitiveRoot_stdAddChar_one (q : ℕ) [NeZero q] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod q)) q := by
  rw [IsPrimitiveRoot.iff_def]
  constructor
  · rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  · intro l hl
    have hl' : ZMod.stdAddChar (l : ZMod q) = ZMod.stdAddChar (0 : ZMod q) := by
      rw [AddChar.map_zero_eq_one, ← hl, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
    have hz : (l : ZMod q) = 0 := ZMod.injective_stdAddChar hl'
    exact (ZMod.natCast_eq_zero_iff l q).mp hz

private theorem rat_coeff_eq_of_sum_stdAddChar_eq_zero {q : ℕ} [Fact q.Prime]
    (g : ZMod q → ℚ) (hsum : (∑ j : ZMod q, (g j : ℂ) * ZMod.stdAddChar j) = 0) :
    ∀ j₁ j₂ : ZMod q, g j₁ = g j₂ := by
  have hq_prime : q.Prime := Fact.out
  have hq_pos : 0 < q := hq_prime.pos
  have : NeZero q := ⟨hq_pos.ne'⟩
  let ζ : ℂ := ZMod.stdAddChar (1 : ZMod q)
  have hζ : IsPrimitiveRoot ζ q := isPrimitiveRoot_stdAddChar_one q
  let P : Polynomial ℚ := ∑ k ∈ Finset.range q, Polynomial.C (g (k : ZMod q)) * Polynomial.X ^ k
  have hP_eval : Polynomial.aeval ζ P = 0 := by
    simp only [P, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast]
    have hreidx :
        (∑ k ∈ Finset.range q, (g (k : ZMod q) : ℂ) * ζ ^ k) =
          ∑ j : ZMod q, (g j : ℂ) * ZMod.stdAddChar j := by
      let e : Fin q ≃ ZMod q :=
        { toFun := fun k ↦ (k.val : ZMod q)
          invFun := fun j ↦ ⟨j.val, j.val_lt⟩
          left_inv := fun k ↦ Fin.ext (ZMod.val_natCast_of_lt k.isLt)
          right_inv := fun j ↦ ZMod.natCast_zmod_val j }
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (g (k : ZMod q) : ℂ) * ζ ^ k)]
      refine Fintype.sum_equiv e _ _ fun k ↦ ?_
      change (g (k.val : ZMod q) : ℂ) * ζ ^ k.val =
        (g (k.val : ZMod q) : ℂ) * ZMod.stdAddChar (k.val : ZMod q)
      congr 1
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
    rw [hreidx, hsum]
  have hmin : Polynomial.cyclotomic q ℚ = minpoly ℚ ζ :=
    hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hq_pos)
  have hdvd : Polynomial.cyclotomic q ℚ ∣ P := by
    rw [hmin]
    exact minpoly.dvd ℚ ζ hP_eval
  rcases hdvd with ⟨Q, hQ⟩
  have hP_deg : P.natDegree ≤ q - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hklt : k < q := Finset.mem_range.mp hk
    calc
      (Polynomial.C (g (k : ZMod q)) * Polynomial.X ^ k).natDegree
          ≤ (Polynomial.C (g (k : ZMod q))).natDegree + (Polynomial.X ^ k).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 0 + k := by simp
      _ ≤ q - 1 := by omega
  have hQ_const : ∃ c : ℚ, Q = Polynomial.C c := by
    by_cases hQ0 : Q = 0
    · exact ⟨0, by simp [hQ0]⟩
    · have hcyc_ne : Polynomial.cyclotomic q ℚ ≠ 0 := Polynomial.cyclotomic_ne_zero q ℚ
      have hdeg_mul : (Polynomial.cyclotomic q ℚ * Q).natDegree =
          (Polynomial.cyclotomic q ℚ).natDegree + Q.natDegree :=
        Polynomial.natDegree_mul hcyc_ne hQ0
      have hcyc_deg : (Polynomial.cyclotomic q ℚ).natDegree = q - 1 := by
        rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hq_prime]
      rw [hQ, hdeg_mul, hcyc_deg] at hP_deg
      have hQdeg0 : Q.natDegree = 0 := by omega
      exact ⟨Q.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hQdeg0⟩
  rcases hQ_const with ⟨c, rfl⟩
  have hP_coeff (k : ℕ) (hk : k < q) : P.coeff k = g (k : ZMod q) := by
    change (Polynomial.lcoeff ℚ k) P = g (k : ZMod q)
    dsimp only [P]
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik.symm]
    · intro habs; exact (habs (Finset.mem_range.mpr hk)).elim
  have hPhi_coeff (k : ℕ) (hk : k < q) :
      (Polynomial.cyclotomic q ℚ * Polynomial.C c).coeff k = c := by
    rw [Polynomial.cyclotomic_prime, Polynomial.coeff_mul_C]
    change (Polynomial.lcoeff ℚ k) (∑ i ∈ Finset.range q, Polynomial.X ^ i) * c = c
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik.symm]
    · intro habs; exact (habs (Finset.mem_range.mpr hk)).elim
  have hconst (j : ZMod q) : g j = c := by
    have h1 := hP_coeff j.val j.val_lt
    have h2 := hPhi_coeff j.val j.val_lt
    rw [ZMod.natCast_zmod_val] at h1
    rw [← h1, hQ, h2]
  intro j₁ j₂
  rw [hconst j₁, hconst j₂]

/-- For prime $q \ge 120$, $\hat{1}_A(\delta_1, \delta_2) \ne 0$ whenever $\delta_1 \in E$. -/
theorem fourierTransform_kolountzakisMatolcsiA_ne_zero_of_mem_nonRootSetE
    {q : ℕ} [Fact q.Prime] (hq : 120 ≤ q) {δ₁ : GroupG1} (hδ₁ : δ₁ ∈ nonRootSetE)
    (δ₂ : GroupG2 q) :
    fourierTransform (setIndicator (kolountzakisMatolcsiA q)) (charG q δ₁ δ₂) ≠ 0 := by
  classical
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  intro hzero
  rw [fourierTransform_kolountzakisMatolcsiA] at hzero
  obtain ⟨⟨u₂₁, hu₂₁⟩, ⟨u₂₂, hu₂₂⟩⟩ :=
    exists_layer_innerSum_zero_and_pos_of_mem_nonRootSetE (q := q) hq hδ₁
  let β : ZMod q → ℚ := fun u₂ ↦
    if ∃ c : ZMod 6, δ₁ = c • permVecV (layerPerm u₂.val) then (6 ^ 4 : ℚ) else 0
  have hβ_eq (u₂ : ZMod q) :
      (∑ u₁ : GroupG1 with u₁ ∈ layerSubgroupA u₂.val, charG1 δ₁ u₁) = (β u₂ : ℂ) := by
    have heq :
        (∑ u₁ : GroupG1 with u₁ ∈ layerSubgroupA u₂.val, charG1 δ₁ u₁) =
          ∑ u₁ : GroupG1 with u₁ ∈ subgroupAPerm (layerPerm u₂.val), charG1 δ₁ u₁ := by
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u₁; simp [layerSubgroupA_def]
    rw [heq, sum_charG1_subgroupAPerm]
    dsimp [β]
    split_ifs <;> norm_num
  have hβ₁ : β u₂₁ = 0 := by
    have h := hβ_eq u₂₁
    rw [hu₂₁] at h
    exact_mod_cast h.symm
  have hβ₂ : β u₂₂ = 6 ^ 4 := by
    have h := hβ_eq u₂₂
    rw [hu₂₂] at h
    exact_mod_cast h.symm
  simp_rw [hβ_eq] at hzero
  by_cases hδ₂ : δ₂ = 0
  · subst hδ₂
    have hsumR : (∑ u₂ : ZMod q, β u₂) = 0 := by
      have hC : ((∑ u₂ : ZMod q, β u₂ : ℚ) : ℂ) = 0 := by
        push_cast
        simpa using hzero
      exact_mod_cast hC
    have hnonneg : ∀ u₂ ∈ (Finset.univ : Finset (ZMod q)), (0 : ℚ) ≤ β u₂ := by
      intro u₂ _
      dsimp [β]
      split_ifs <;> positivity
    have hge : β u₂₂ ≤ ∑ u₂ : ZMod q, β u₂ :=
      Finset.single_le_sum hnonneg (Finset.mem_univ u₂₂)
    rw [hβ₂, hsumR] at hge
    norm_num at hge
  · let g : ZMod q → ℚ := fun j ↦ β (j * δ₂⁻¹)
    have hsum_g : (∑ j : ZMod q, (g j : ℂ) * ZMod.stdAddChar j) = 0 := by
      have heq :
          (∑ j : ZMod q, (g j : ℂ) * ZMod.stdAddChar j) =
            ∑ u₂ : ZMod q, charG2 q δ₂ u₂ * (β u₂ : ℂ) := by
        refine Fintype.sum_equiv (Equiv.mulRight₀ δ₂⁻¹ (inv_ne_zero hδ₂)) _ _ fun j ↦ ?_
        dsimp only [g]
        rw [Equiv.mulRight₀_apply, charG2_apply, mul_assoc, inv_mul_cancel₀ hδ₂, mul_one, mul_comm]
      rw [heq, hzero]
    have hconst := rat_coeff_eq_of_sum_stdAddChar_eq_zero g hsum_g (u₂₁ * δ₂) (u₂₂ * δ₂)
    simp only [g, mul_assoc, mul_inv_cancel₀ hδ₂, mul_one] at hconst
    rw [hβ₁, hβ₂] at hconst
    norm_num at hconst

theorem not_mem_nonRootSetE_of_fourierTransform_kolountzakisMatolcsiA_eq_zero
    {q : ℕ} [Fact q.Prime] (hq : 120 ≤ q) {δ₁ : GroupG1} {δ₂ : GroupG2 q}
    (h : fourierTransform (setIndicator (kolountzakisMatolcsiA q)) (charG q δ₁ δ₂) = 0) :
    δ₁ ∉ nonRootSetE :=
  fun hE ↦ fourierTransform_kolountzakisMatolcsiA_ne_zero_of_mem_nonRootSetE hq hE δ₂ h

/-! #### Two 6-Clique Combinatorial Obstruction in $\mathbb{Z}_6^5$ -/

private def mkPerm5 (f g : Fin 5 → Fin 5) (hfg : ∀ i, g (f i) = i) (hgf : ∀ i, f (g i) = i) :
    Equiv.Perm (Fin 5) :=
  ⟨f, g, hfg, hgf⟩

private theorem mem_nonRootSetE_of_eq {x y : GroupG1} (h : x = y) (hy : y ∈ nonRootSetE) :
    x ∈ nonRootSetE := h ▸ hy

private theorem nonRootSetE_neg {x : GroupG1} (hx : x ∈ nonRootSetE) : -x ∈ nonRootSetE := by
  rcases hx with ⟨c, π, hc, rfl⟩
  refine ⟨-c, π, neg_ne_zero.mpr hc, ?_⟩
  ext i; simp

private theorem nonRootSetE_comp_perm {x : GroupG1} (hx : x ∈ nonRootSetE)
    (σ : Equiv.Perm (Fin 5)) : (fun i ↦ x (σ i)) ∈ nonRootSetE := by
  rcases hx with ⟨c, π, hc, rfl⟩
  exact ⟨c, π * σ, hc, rfl⟩

private theorem mem_nonRootSetE_v3 : (![0, 0, 3, 3, 3] : GroupG1) ∈ nonRootSetE :=
  ⟨3, mkPerm5 ![1, 3, 0, 2, 4] ![2, 0, 3, 1, 4] (by decide) (by decide), by decide, by decide⟩

private theorem mem_nonRootSetE_v2 : (![2, 4, 0, 2, 4] : GroupG1) ∈ nonRootSetE :=
  ⟨2, 1, by decide, by decide⟩

private theorem mem_nonRootSetE_v23 : (![2, 4, 3, 5, 1] : GroupG1) ∈ nonRootSetE :=
  ⟨1, mkPerm5 ![1, 3, 2, 4, 0] ![4, 0, 2, 1, 3] (by decide) (by decide), by decide, by decide⟩

private theorem mem_nonRootSetE_b4 : (![4, 2, 4, 2, 0] : GroupG1) ∈ nonRootSetE :=
  ⟨2, mkPerm5 ![1, 0, 4, 3, 2] ![1, 0, 4, 3, 2] (by decide) (by decide), by decide, by decide⟩

private theorem mem_nonRootSetE_b5 : (![4, 2, 1, 5, 3] : GroupG1) ∈ nonRootSetE :=
  ⟨1, mkPerm5 ![3, 1, 0, 4, 2] ![2, 1, 4, 0, 3] (by decide) (by decide), by decide, by decide⟩

private theorem mem_nonRootSetE_b42 : (![2, 4, 4, 0, 2] : GroupG1) ∈ nonRootSetE :=
  ⟨2, mkPerm5 ![0, 1, 4, 2, 3] ![0, 1, 3, 4, 2] (by decide) (by decide), by decide, by decide⟩

private theorem mem_nonRootSetE_b52 : (![2, 4, 1, 3, 5] : GroupG1) ∈ nonRootSetE :=
  ⟨1, mkPerm5 ![1, 3, 0, 2, 4] ![2, 0, 3, 1, 4] (by decide) (by decide), by decide, by decide⟩

private def cliqueKa : Fin 6 → GroupG1
  | ⟨0, _⟩ => ![0, 0, 0, 0, 0]
  | ⟨1, _⟩ => ![0, 0, 3, 3, 3]
  | ⟨2, _⟩ => ![2, 4, 0, 2, 4]
  | ⟨3, _⟩ => ![2, 4, 3, 5, 1]
  | ⟨4, _⟩ => ![4, 2, 0, 4, 2]
  | ⟨5, _⟩ => ![4, 2, 3, 1, 5]

private def cliqueKb : Fin 6 → GroupG1
  | ⟨0, _⟩ => ![0, 0, 0, 0, 0]
  | ⟨1, _⟩ => ![0, 0, 3, 3, 3]
  | ⟨2, _⟩ => ![2, 4, 0, 2, 4]
  | ⟨3, _⟩ => ![2, 4, 3, 5, 1]
  | ⟨4, _⟩ => ![4, 2, 4, 2, 0]
  | ⟨5, _⟩ => ![4, 2, 1, 5, 3]

private theorem cliqueKa_diff_mem (i j : Fin 6) (hij : i ≠ j) :
    cliqueKa i - cliqueKa j ∈ nonRootSetE := by
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact mem_nonRootSetE_of_eq (by decide) mem_nonRootSetE_v3
    | exact mem_nonRootSetE_of_eq (by decide) mem_nonRootSetE_v2
    | exact mem_nonRootSetE_of_eq (by decide) mem_nonRootSetE_v23
    | exact mem_nonRootSetE_of_eq (by decide) (nonRootSetE_neg mem_nonRootSetE_v2)
    | exact mem_nonRootSetE_of_eq (by decide) (nonRootSetE_neg mem_nonRootSetE_v23)

private theorem cliqueKb_diff_mem (i j : Fin 6) (hij : i ≠ j) :
    cliqueKb i - cliqueKb j ∈ nonRootSetE := by
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact mem_nonRootSetE_of_eq (by decide) mem_nonRootSetE_v3
    | exact mem_nonRootSetE_of_eq (by decide) mem_nonRootSetE_v2
    | exact mem_nonRootSetE_of_eq (by decide) mem_nonRootSetE_v23
    | exact mem_nonRootSetE_of_eq (by decide) mem_nonRootSetE_b4
    | exact mem_nonRootSetE_of_eq (by decide) mem_nonRootSetE_b5
    | exact mem_nonRootSetE_of_eq (by decide) mem_nonRootSetE_b42
    | exact mem_nonRootSetE_of_eq (by decide) mem_nonRootSetE_b52
    | exact mem_nonRootSetE_of_eq (by decide) (nonRootSetE_neg mem_nonRootSetE_v2)
    | exact mem_nonRootSetE_of_eq (by decide) (nonRootSetE_neg mem_nonRootSetE_v23)
    | exact mem_nonRootSetE_of_eq (by decide) (nonRootSetE_neg mem_nonRootSetE_b4)
    | exact mem_nonRootSetE_of_eq (by decide) (nonRootSetE_neg mem_nonRootSetE_b5)
    | exact mem_nonRootSetE_of_eq (by decide) (nonRootSetE_neg mem_nonRootSetE_b42)
    | exact mem_nonRootSetE_of_eq (by decide) (nonRootSetE_neg mem_nonRootSetE_b52)

private def projMod3 : GroupG1 →+ (Fin 5 → ZMod 3) where
  toFun x i := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) (x i)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

private def sumMod3 : (Fin 5 → ZMod 3) →+ ZMod 3 where
  toFun y := ∑ i : Fin 5, y i
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

private def sliceM (r : ZMod 3) : Finset GroupG1 :=
  Finset.univ.filter fun x ↦ sumMod3 (projMod3 x) = r

private theorem castHom_six_to_three (a : ZMod 6) :
    ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) a = (a.val : ZMod 3) := by
  fin_cases a <;> rfl

private theorem sumMod3_projMod3_lift (r' : ZMod 3) :
    sumMod3 (projMod3 ![(r'.val : ZMod 6), 0, 0, 0, 0]) = r' := by
  fin_cases r' <;>
    simp only [sumMod3, projMod3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.sum_univ_five,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, castHom_six_to_three] <;>
    rfl

private theorem card_sliceM (r : ZMod 3) : (sliceM r).card = 6 * 432 := by
  have hshift (r' : ZMod 3) : (sliceM r').card = (sliceM 0).card := by
    let v : GroupG1 := ![(r'.val : ZMod 6), 0, 0, 0, 0]
    let e : GroupG1 ≃ GroupG1 := Equiv.addRight v
    refine Finset.card_bij (fun x _ ↦ e.symm x) ?_ ?_ ?_
    · intro x hx
      rw [sliceM, Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsum : sumMod3 (projMod3 (e.symm x)) + sumMod3 (projMod3 v) = r' := by
        rw [← map_add, ← map_add]
        have : e.symm x + v = x := e.apply_symm_apply x
        rw [this, hx.2]
      rw [sumMod3_projMod3_lift r'] at hsum
      exact add_right_cancel (hsum.trans (zero_add r').symm)
    · intro x₁ _ x₂ _ h; exact e.symm.injective h
    · intro y hy
      refine ⟨e y, ?_, e.symm_apply_apply y⟩
      rw [sliceM, Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change sumMod3 (projMod3 (y + v)) = r'
      rw [map_add, map_add, hy.2, sumMod3_projMod3_lift r', zero_add]
  have hpart : ∑ r' : ZMod 3, (sliceM r').card = Fintype.card GroupG1 := by
    have := Finset.card_eq_sum_card_fiberwise
      (f := fun x : GroupG1 ↦ sumMod3 (projMod3 x))
      (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    simpa [sliceM] using this.symm
  simp_rw [hshift] at hpart
  have hG1 : Fintype.card GroupG1 = 6 ^ 5 := by simp [GroupG1]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, hG1] at hpart
  rw [hshift r]
  omega

private theorem clique_translate_sum_le_one {U : Finset GroupG1}
    (hU : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → x - y ∉ nonRootSetE)
    {K : Fin 6 → GroupG1} (hK : ∀ i j : Fin 6, i ≠ j → K i - K j ∈ nonRootSetE)
    (t : GroupG1) :
    (∑ i : Fin 6, if t + K i ∈ U then (1 : ℕ) else 0) ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hcard : 1 < (Finset.univ.filter fun i : Fin 6 ↦ t + K i ∈ U).card := by
    rwa [Finset.card_filter]
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
  rw [Finset.mem_filter] at hi hj
  have hne : t + K i ≠ t + K j := fun heq ↦ by
    have h0 : K i - K j = 0 := sub_eq_zero.mpr (add_left_cancel heq)
    rcases hK i j hij with ⟨c, π, hc, hce⟩
    rw [h0] at hce
    exact hc (smul_permVecV_injective π (by simpa using hce.symm))
  have hdiff : (t + K i) - (t + K j) = K i - K j := by abel
  exact hU _ hi.2 _ hj.2 hne (hdiff ▸ hK i j hij)

private theorem clique_translate_sum_eq_one {U : Finset GroupG1}
    (hU : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → x - y ∉ nonRootSetE)
    (hUcard : U.card = 6 ^ 4)
    {K : Fin 6 → GroupG1} (hK : ∀ i j : Fin 6, i ≠ j → K i - K j ∈ nonRootSetE)
    (t : GroupG1) :
    (∑ i : Fin 6, if t + K i ∈ U then (1 : ℕ) else 0) = 1 := by
  let f : GroupG1 → ℕ := fun x ↦ ∑ i : Fin 6, if x + K i ∈ U then (1 : ℕ) else 0
  have hle : ∀ x ∈ (Finset.univ : Finset GroupG1), f x ≤ 1 :=
    fun x _ ↦ clique_translate_sum_le_one hU hK x
  have hsum : ∑ x : GroupG1, f x = ∑ _x : GroupG1, (1 : ℕ) := by
    have hswap :
        ∑ x : GroupG1, f x = ∑ i : Fin 6, ∑ x : GroupG1, if x + K i ∈ U then 1 else 0 :=
      Finset.sum_comm
    rw [hswap]
    have hinner (i : Fin 6) : (∑ x : GroupG1, if x + K i ∈ U then (1 : ℕ) else 0) = U.card := by
      have hbij : (∑ x : GroupG1, if x + K i ∈ U then (1 : ℕ) else 0) =
          ∑ y : GroupG1, if y ∈ U then (1 : ℕ) else 0 :=
        Fintype.sum_equiv (Equiv.addRight (K i)) _ _ fun x ↦ rfl
      rw [hbij, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [hinner, hUcard]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, smul_eq_mul, mul_one]
    have hG1 : Fintype.card GroupG1 = 6 ^ 5 := by simp [GroupG1]
    rw [hG1]
    norm_num
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum t (Finset.mem_univ t)

private theorem projMod3_cliqueKa_five :
    projMod3 (cliqueKa 5) = projMod3 (cliqueKa 4) := by
  ext i
  fin_cases i <;>
    simp only [projMod3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, cliqueKa, castHom_six_to_three] <;>
    rfl

private theorem projMod3_cliqueKb_five :
    projMod3 (cliqueKb 5) = projMod3 (cliqueKb 4) := by
  ext i
  fin_cases i <;>
    simp only [projMod3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, cliqueKb, castHom_six_to_three] <;>
    rfl

private theorem projMod3_cliqueKb_sub_cliqueKa_four :
    projMod3 (cliqueKb 4) - projMod3 (cliqueKa 4) = ![0, 0, 1, 1, 1] := by
  ext i
  fin_cases i <;>
    simp only [Pi.sub_apply, projMod3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, cliqueKa, cliqueKb,
      castHom_six_to_three] <;>
    rfl

private theorem cliqueKa_eq_cliqueKb_0 : cliqueKa 0 = cliqueKb 0 := by ext i; fin_cases i <;> rfl
private theorem cliqueKa_eq_cliqueKb_1 : cliqueKa 1 = cliqueKb 1 := by ext i; fin_cases i <;> rfl
private theorem cliqueKa_eq_cliqueKb_2 : cliqueKa 2 = cliqueKb 2 := by ext i; fin_cases i <;> rfl
private theorem cliqueKa_eq_cliqueKb_3 : cliqueKa 3 = cliqueKb 3 := by ext i; fin_cases i <;> rfl

private theorem cliqueKa_pair_eq_cliqueKb_pair {U : Finset GroupG1}
    (hU : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → x - y ∉ nonRootSetE)
    (hUcard : U.card = 6 ^ 4) (t : GroupG1) :
    (if t + cliqueKa 4 ∈ U then (1 : ℕ) else 0) +
        (if t + cliqueKa 5 ∈ U then (1 : ℕ) else 0) =
      (if t + cliqueKb 4 ∈ U then (1 : ℕ) else 0) +
        (if t + cliqueKb 5 ∈ U then (1 : ℕ) else 0) := by
  have ha := clique_translate_sum_eq_one hU hUcard cliqueKa_diff_mem t
  have hb := clique_translate_sum_eq_one hU hUcard cliqueKb_diff_mem t
  simp only [Fin.sum_univ_six] at ha hb
  rw [cliqueKa_eq_cliqueKb_0, cliqueKa_eq_cliqueKb_1, cliqueKa_eq_cliqueKb_2,
    cliqueKa_eq_cliqueKb_3] at ha
  have hab :
      ((if t + cliqueKb 0 ∈ U then (1 : ℕ) else 0) +
        (if t + cliqueKb 1 ∈ U then (1 : ℕ) else 0) +
        (if t + cliqueKb 2 ∈ U then (1 : ℕ) else 0) +
        (if t + cliqueKb 3 ∈ U then (1 : ℕ) else 0)) +
        ((if t + cliqueKa 4 ∈ U then (1 : ℕ) else 0) +
          (if t + cliqueKa 5 ∈ U then (1 : ℕ) else 0)) =
      ((if t + cliqueKb 0 ∈ U then (1 : ℕ) else 0) +
        (if t + cliqueKb 1 ∈ U then (1 : ℕ) else 0) +
        (if t + cliqueKb 2 ∈ U then (1 : ℕ) else 0) +
        (if t + cliqueKb 3 ∈ U then (1 : ℕ) else 0)) +
        ((if t + cliqueKb 4 ∈ U then (1 : ℕ) else 0) +
          (if t + cliqueKb 5 ∈ U then (1 : ℕ) else 0)) := by
    rw [← add_assoc, ← add_assoc, ha, hb]
  exact Nat.add_left_cancel hab

private theorem sum_fiber_translate_eq_card {U : Finset GroupG1}
    (z : Fin 5 → ZMod 3) (a : GroupG1) :
    (∑ t ∈ Finset.univ.filter (fun x : GroupG1 ↦ projMod3 x = z),
      if t + a ∈ U then (1 : ℕ) else 0) =
      (U.filter fun x ↦ projMod3 x = z + projMod3 a).card := by
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun t _ ↦ t + a) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_filter] at ht
    rw [Finset.mem_filter]
    exact ⟨ht.2, by rw [map_add, ht.1.2]⟩
  · intro t₁ _ t₂ _ h; exact add_right_cancel h
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨x - a, ?_, sub_add_cancel x a⟩
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, ?_⟩, by simpa [sub_add_cancel] using hx.1⟩
    rw [map_sub, hx.2, add_sub_cancel_right]

private theorem fiber_invariant_base {U : Finset GroupG1}
    (hU : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → x - y ∉ nonRootSetE)
    (hUcard : U.card = 6 ^ 4) (y : Fin 5 → ZMod 3) :
    (U.filter fun x ↦ projMod3 x = y).card =
      (U.filter fun x ↦ projMod3 x = y + ![0, 0, 1, 1, 1]).card := by
  let z₀ : Fin 5 → ZMod 3 := y - projMod3 (cliqueKa 4)
  have hsum_eq :
      (∑ t ∈ Finset.univ.filter (fun x : GroupG1 ↦ projMod3 x = z₀),
        ((if t + cliqueKa 4 ∈ U then (1 : ℕ) else 0) +
          (if t + cliqueKa 5 ∈ U then (1 : ℕ) else 0))) =
      (∑ t ∈ Finset.univ.filter (fun x : GroupG1 ↦ projMod3 x = z₀),
        ((if t + cliqueKb 4 ∈ U then (1 : ℕ) else 0) +
          (if t + cliqueKb 5 ∈ U then (1 : ℕ) else 0))) :=
    Finset.sum_congr rfl fun t _ ↦ cliqueKa_pair_eq_cliqueKb_pair hU hUcard t
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_fiber_translate_eq_card, sum_fiber_translate_eq_card,
    sum_fiber_translate_eq_card, sum_fiber_translate_eq_card] at hsum_eq
  have hleft : z₀ + projMod3 (cliqueKa 4) = y := sub_add_cancel y _
  have hright : z₀ + projMod3 (cliqueKb 4) = y + ![0, 0, 1, 1, 1] := by
    rw [← projMod3_cliqueKb_sub_cliqueKa_four]; dsimp [z₀]; abel
  rw [projMod3_cliqueKa_five, projMod3_cliqueKb_five, hleft, hright] at hsum_eq
  have h2 : 2 * (U.filter fun x ↦ projMod3 x = y).card =
      2 * (U.filter fun x ↦ projMod3 x = y + ![0, 0, 1, 1, 1]).card := by
    rw [two_mul, two_mul]
    exact hsum_eq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2

/-- Any $E$-avoiding subset $U \subseteq \mathbb{Z}_6^5$ has $|U| < 6^4$ (`main.tex:215`, `[tnos]`).
-/
theorem ncard_lt_of_pairwise_not_mem_nonRootSetE {U : Set GroupG1}
    (hU : U.Pairwise fun x y ↦ x - y ∉ nonRootSetE) :
    U.ncard < 6 ^ 4 := by
  classical
  let Uf : Finset GroupG1 := U.toFinset
  have hUf_card : Uf.card = U.ncard := by
    rw [Set.ncard_eq_toFinset_card' U, Set.toFinset_card]
  have hUf : ∀ x ∈ Uf, ∀ y ∈ Uf, x ≠ y → x - y ∉ nonRootSetE := by
    intro x hx y hy hne
    exact hU (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy) hne
  rw [← hUf_card]
  by_contra hge
  push Not at hge
  -- Step 1: Bound `|Uf ∩ sliceM r| ≤ 432` for every `r : ZMod 3` using the 6-clique `c • baseVecV`.
  let K0 : Fin 6 → GroupG1 := fun i ↦ (i.val : ZMod 6) • baseVecV
  have hK0_clique : ∀ i j : Fin 6, i ≠ j → K0 i - K0 j ∈ nonRootSetE := by
    intro i j hij
    have hne : (i.val : ZMod 6) - (j.val : ZMod 6) ≠ 0 := by
      intro h0
      have hEq : (i.val : ZMod 6) = (j.val : ZMod 6) := sub_eq_zero.mp h0
      have hval := congr_arg ZMod.val hEq
      rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hval
      exact hij (Fin.ext hval)
    refine ⟨(i.val : ZMod 6) - (j.val : ZMod 6), 1, hne, ?_⟩
    ext k; simp [K0, sub_mul]
  have hK0_slice (i : Fin 6) : sumMod3 (projMod3 (K0 i)) = 0 := by
    fin_cases i <;>
      simp only [sumMod3, projMod3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, K0, Pi.smul_apply,
        smul_eq_mul, baseVecV, Fin.sum_univ_five, Matrix.cons_val, castHom_six_to_three] <;>
      rfl
  have hslice_le (r : ZMod 3) : (Uf ∩ sliceM r).card ≤ 432 := by
    have hdouble :
        (∑ t ∈ sliceM r, ∑ i : Fin 6, if t + K0 i ∈ Uf then (1 : ℕ) else 0) =
          6 * (Uf ∩ sliceM r).card := by
      rw [Finset.sum_comm]
      have hinner (i : Fin 6) :
          (∑ t ∈ sliceM r, if t + K0 i ∈ Uf then (1 : ℕ) else 0) = (Uf ∩ sliceM r).card := by
        rw [← Finset.card_filter]
        refine Finset.card_bij (fun t _ ↦ t + K0 i) ?_ ?_ ?_
        · intro t ht
          rw [Finset.mem_filter] at ht
          rw [Finset.mem_inter]
          refine ⟨ht.2, ?_⟩
          rw [sliceM, Finset.mem_filter] at ht ⊢
          exact ⟨Finset.mem_univ _, by rw [map_add, map_add, ht.1.2, hK0_slice i, add_zero]⟩
        · intro t₁ _ t₂ _ h; exact add_right_cancel h
        · intro x hx
          rw [Finset.mem_inter] at hx
          refine ⟨x - K0 i, ?_, sub_add_cancel x (K0 i)⟩
          rw [Finset.mem_filter]
          refine ⟨?_, by simpa [sub_add_cancel] using hx.1⟩
          rw [sliceM, Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ _, by rw [map_sub, map_sub, hx.2.2, hK0_slice i, sub_zero]⟩
      simp [hinner]
    have hle_sum :
        (∑ t ∈ sliceM r, ∑ i : Fin 6, if t + K0 i ∈ Uf then (1 : ℕ) else 0) ≤ (sliceM r).card := by
      calc
        _ ≤ ∑ _t ∈ sliceM r, (1 : ℕ) :=
          Finset.sum_le_sum fun t _ ↦ clique_translate_sum_le_one hUf hK0_clique t
        _ = (sliceM r).card := by simp
    rw [hdouble, card_sliceM r] at hle_sum
    omega
  have hpartU :
      Uf.card = (Uf ∩ sliceM 0).card + (Uf ∩ sliceM 1).card + (Uf ∩ sliceM 2).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun x : GroupG1 ↦ sumMod3 (projMod3 x))
      (s := Uf) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    have hmatch (r : ZMod 3) :
        (Uf.filter fun x ↦ sumMod3 (projMod3 x) = r) = Uf ∩ sliceM r := by
      ext x; simp [sliceM]
    simp_rw [hmatch] at hfib
    have huniv3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [hfib, huniv3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, add_assoc]
  have h0_le := hslice_le 0
  have h1_le := hslice_le 1
  have h2_le := hslice_le 2
  have hUf_eq : Uf.card = 6 ^ 4 := by omega
  have hM0_eq : (Uf ∩ sliceM 0).card = 432 := by omega
  -- Step 2: Fiber count `F` is invariant under every permutation of `![0, 0, 1, 1, 1]`.
  let F : (Fin 5 → ZMod 3) → ℕ := fun y ↦ (Uf.filter fun x ↦ projMod3 x = y).card
  have hF_perm (σ : Equiv.Perm (Fin 5)) (y : Fin 5 → ZMod 3) :
      F y = F (y + fun i ↦ (![0, 0, 1, 1, 1] : Fin 5 → ZMod 3) (σ i)) := by
    let eσ : GroupG1 ≃ GroupG1 :=
      { toFun := fun x i ↦ x (σ.symm i)
        invFun := fun x i ↦ x (σ i)
        left_inv := fun x ↦ by ext i; simp
        right_inv := fun x ↦ by ext i; simp }
    let Uσ : Finset GroupG1 := Uf.map eσ.toEmbedding
    have hUσ_card : Uσ.card = 6 ^ 4 := by simp [Uσ, hUf_eq]
    have hUσ : ∀ x ∈ Uσ, ∀ y ∈ Uσ, x ≠ y → x - y ∉ nonRootSetE := by
      intro x hx y hy hne hmem
      rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
      rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
      have hne' : x' ≠ y' := fun h ↦ hne (congr_arg eσ h)
      have hdiff : x' - y' = fun i ↦ (eσ x' - eσ y') (σ i) := by
        ext i; simp [eσ]
      exact hUf x' hx' y' hy' hne' (hdiff ▸ nonRootSetE_comp_perm hmem σ)
    have hFσ (z : Fin 5 → ZMod 3) :
        (Uσ.filter fun x ↦ projMod3 x = z).card = F (fun i ↦ z (σ i)) := by
      refine Finset.card_bij (fun x _ ↦ eσ.symm x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        rcases Finset.mem_map.mp hx.1 with ⟨x', hx', rfl⟩
        refine ⟨by simpa [eσ] using hx', ?_⟩
        ext i
        have := congr_fun hx.2 (σ i)
        simpa [projMod3, eσ] using this
      · intro x₁ _ x₂ _ h; exact eσ.symm.injective h
      · intro x' hx'
        rw [Finset.mem_filter] at hx'
        refine ⟨eσ x', ?_, eσ.symm_apply_apply x'⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_map.mpr ⟨x', hx'.1, rfl⟩, ?_⟩
        ext i
        have := congr_fun hx'.2 (σ.symm i)
        simpa [projMod3, eσ] using this
    have hinv := fiber_invariant_base hUσ hUσ_card (fun i ↦ y (σ.symm i))
    rw [hFσ, hFσ] at hinv
    have hlhs : (fun i ↦ (fun j ↦ y (σ.symm j)) (σ i)) = y := by ext i; simp
    have hrhs :
        (fun i ↦ ((fun j ↦ y (σ.symm j)) + (![0, 0, 1, 1, 1] : Fin 5 → ZMod 3)) (σ i)) =
          y + fun i ↦ (![0, 0, 1, 1, 1] : Fin 5 → ZMod 3) (σ i) := by
      ext i; simp
    rwa [hlhs, hrhs] at hinv
  -- Step 3: `F` is invariant under `δ_i - δ_j` for all `i, j : Fin 5`, hence constant on `H_3`.
  have hF_step (i j : Fin 5) (y : Fin 5 → ZMod 3) :
      F (y + Pi.single i (1 : ZMod 3) - Pi.single j (1 : ZMod 3)) = F y := by
    by_cases hij : i = j
    · subst hij; simp
    · let d0 : Fin 5 → ZMod 3 := ![0, 0, 1, 1, 1]
      let σ10 : Equiv.Perm (Fin 5) :=
        mkPerm5 ![2, 0, 1, 3, 4] ![1, 2, 0, 3, 4] (by decide) (by decide)
      let σ20 : Equiv.Perm (Fin 5) :=
        mkPerm5 ![0, 2, 1, 3, 4] ![0, 2, 1, 3, 4] (by decide) (by decide)
      have hdiff0 :
          (fun m ↦ d0 (σ10 m)) - (fun m ↦ d0 (σ20 m)) =
            Pi.single (0 : Fin 5) (1 : ZMod 3) - Pi.single (1 : Fin 5) (1 : ZMod 3) := by
        ext m; fin_cases m <;> decide
      let τ1 : Equiv.Perm (Fin 5) := Equiv.swap i (0 : Fin 5)
      let τ2 : Equiv.Perm (Fin 5) := Equiv.swap (τ1 j) (1 : Fin 5)
      let τ : Equiv.Perm (Fin 5) := τ2 * τ1
      have hτj0 : τ1 j ≠ 0 := by
        intro h0
        have hEq : τ1 j = τ1 i := by rw [h0]; exact (Equiv.swap_apply_left i 0).symm
        exact hij (τ1.injective hEq).symm
      have hτi : τ i = 0 := by
        change τ2 (τ1 i) = 0
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hτj0.symm (by decide)]
      have hτj : τ j = 1 := Equiv.swap_apply_left (τ1 j) 1
      let v1 : Fin 5 → ZMod 3 := fun m ↦ d0 ((σ10 * τ) m)
      let v2 : Fin 5 → ZMod 3 := fun m ↦ d0 ((σ20 * τ) m)
      have hv_diff : v1 - v2 = Pi.single i (1 : ZMod 3) - Pi.single j (1 : ZMod 3) := by
        ext m
        have hm := congr_fun hdiff0 (τ m)
        simp only [Pi.sub_apply] at hm ⊢
        change d0 (σ10 (τ m)) - d0 (σ20 (τ m)) = _
        rw [hm]
        have hi_iff : τ m = 0 ↔ m = i := by
          rw [← hτi]; exact τ.injective.eq_iff
        have hj_iff : τ m = 1 ↔ m = j := by
          rw [← hτj]; exact τ.injective.eq_iff
        simp only [Pi.single_apply, hi_iff, hj_iff]
      have h1 := hF_perm (σ10 * τ) y
      have h2 := hF_perm (σ20 * τ) (y + v1 - v2)
      change F y = F (y + v1) at h1
      change F (y + v1 - v2) = F (y + v1 - v2 + v2) at h2
      rw [sub_add_cancel] at h2
      have hrew : y + Pi.single i (1 : ZMod 3) - Pi.single j (1 : ZMod 3) = y + v1 - v2 := by
        rw [add_sub_assoc, ← hv_diff, ← add_sub_assoc]
      rw [hrew, h2, ← h1]
  have hF_const (y : Fin 5 → ZMod 3) (hy : sumMod3 y = 0) : F y = F 0 := by
    have hF_add_n (i : Fin 5) (n : ℕ) (z : Fin 5 → ZMod 3) :
        F (z + (n : ZMod 3) • (Pi.single i (1 : ZMod 3) - Pi.single (4 : Fin 5) (1 : ZMod 3))) =
          F z := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep :
            z + ((n + 1 : ℕ) : ZMod 3) •
                (Pi.single i (1 : ZMod 3) - Pi.single (4 : Fin 5) (1 : ZMod 3)) =
              (z + (n : ZMod 3) •
                (Pi.single i (1 : ZMod 3) - Pi.single (4 : Fin 5) (1 : ZMod 3))) +
                Pi.single i (1 : ZMod 3) - Pi.single (4 : Fin 5) (1 : ZMod 3) := by
          push_cast
          rw [add_smul, one_smul, add_sub_assoc, add_assoc]
        rw [hstep, hF_step i 4, ih]
    have hdecomp :
        y = (0 : Fin 5 → ZMod 3) +
            ((y 0).val : ZMod 3) • (Pi.single 0 1 - Pi.single 4 1) +
            ((y 1).val : ZMod 3) • (Pi.single 1 1 - Pi.single 4 1) +
            ((y 2).val : ZMod 3) • (Pi.single 2 1 - Pi.single 4 1) +
            ((y 3).val : ZMod 3) • (Pi.single 3 1 - Pi.single 4 1) := by
      have hsum0 : y 0 + y 1 + y 2 + y 3 + y 4 = 0 := by
        simpa [sumMod3, Fin.sum_univ_five] using hy
      ext m
      fin_cases m
      · simp
      · simp
      · simp
      · simp
      · simp only [Fin.reduceFinMk, Pi.add_apply, Pi.zero_apply, Pi.smul_apply,
          Pi.sub_apply, smul_eq_mul, ZMod.natCast_zmod_val, Pi.single_apply]
        have h4 : y 4 = -(y 0 + y 1 + y 2 + y 3) := eq_neg_of_add_eq_zero_right hsum0
        rw [h4]
        norm_num
        ring
    rw [hdecomp, hF_add_n 3, hF_add_n 2, hF_add_n 1, hF_add_n 0]
  -- Step 4: Count `|Uf ∩ sliceM 0| = 81 * F 0`, contradicting `81 ∤ 432`.
  let H3 : Finset (Fin 5 → ZMod 3) := Finset.univ.filter fun y ↦ sumMod3 y = 0
  have hH3_card : H3.card = 81 := by
    let eH : (Fin 4 → ZMod 3) → (Fin 5 → ZMod 3) :=
      fun f ↦ ![f 0, f 1, f 2, f 3, -(f 0 + f 1 + f 2 + f 3)]
    have hbij : H3.card = (Finset.univ : Finset (Fin 4 → ZMod 3)).card := by
      refine (Finset.card_bij (fun f _ ↦ eH f) ?_ ?_ ?_).symm
      · intro f _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp [eH, sumMod3, Fin.sum_univ_five]
      · intro f₁ _ f₂ _ h
        ext i
        fin_cases i
        · exact congr_fun h 0
        · exact congr_fun h 1
        · exact congr_fun h 2
        · exact congr_fun h 3
      · intro y hy
        rw [Finset.mem_filter] at hy
        refine ⟨fun i : Fin 4 ↦ y i.castSucc, Finset.mem_univ _, ?_⟩
        have hsum0 : y 0 + y 1 + y 2 + y 3 + y 4 = 0 := by
          simpa [sumMod3, Fin.sum_univ_five] using hy.2
        ext m
        fin_cases m
        · simp [eH]
        · simp [eH]
        · simp [eH]
        · simp [eH]
        · change -(y 0 + y 1 + y 2 + y 3) = y 4
          exact (eq_neg_of_add_eq_zero_right hsum0).symm
    rw [hbij, Finset.card_univ]
    decide
  have hsum_M0 : ∑ y ∈ H3, F y = (Uf ∩ sliceM 0).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := projMod3) (s := Uf ∩ sliceM 0) (t := H3) (fun x hx ↦ by
        rw [Finset.mem_coe, Finset.mem_inter, sliceM, Finset.mem_filter] at hx
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.2⟩))
    rw [hfib]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    dsimp only [F]
    congr 1
    ext x
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_inter, sliceM, Finset.mem_filter]
    constructor
    · intro hx; exact ⟨⟨hx.1, Finset.mem_univ _, hx.2 ▸ (Finset.mem_filter.mp hy).2⟩, hx.2⟩
    · intro hx; exact ⟨hx.1.1, hx.2⟩
  have hsum_const : ∑ y ∈ H3, F y = 81 * F 0 := by
    calc
      ∑ y ∈ H3, F y = ∑ _y ∈ H3, F 0 :=
        Finset.sum_congr rfl fun y hy ↦ hF_const y (Finset.mem_filter.mp hy).2
      _ = H3.card * F 0 := by simp
      _ = 81 * F 0 := by rw [hH3_card]
  rw [hsum_const, hM0_eq] at hsum_M0
  omega

/-- For prime $q \ge 120$, any pairwise orthogonal character set on $A \subset G$ has cardinality
at most $6^4 q - 1$ (`main.tex:379, 383`). -/
theorem ncard_le_of_isPairwiseOrthogonalOn_kolountzakisMatolcsiA
    {q : ℕ} [Fact q.Prime] (hq : 120 ≤ q) {S : Set (AddChar (GroupG q) ℂ)}
    (hS : IsPairwiseOrthogonalOn (kolountzakisMatolcsiA q) S) :
    S.ncard ≤ 6 ^ 4 * q - 1 := by
  classical
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  rw [isPairwiseOrthogonalOn_iff] at hS
  let T : Finset (GroupG q) := Finset.univ.filter fun g : GroupG q ↦ charG q g.1 g.2 ∈ S
  have hS_card : S.ncard = T.card := by
    rw [Set.ncard_eq_toFinset_card' S]
    refine Finset.card_bij (fun χ _ ↦ (charGEquiv q).symm χ) ?_ ?_ ?_
    · intro χ hχ
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have happly : charG q ((charGEquiv q).symm χ).1 ((charGEquiv q).symm χ).2 = χ :=
        (charGEquiv q).apply_symm_apply χ
      rw [happly]
      exact Set.mem_toFinset.mp hχ
    · intro χ₁ _ χ₂ _ h; exact (charGEquiv q).symm.injective h
    · intro g hg
      rw [Finset.mem_filter] at hg
      refine ⟨charG q g.1 g.2, Set.mem_toFinset.mpr hg.2, ?_⟩
      exact (charGEquiv q).symm_apply_apply g
  have hfiber (γ₂ : GroupG2 q) :
      (T.filter fun g : GroupG q ↦ g.2 = γ₂).card ≤ 6 ^ 4 - 1 := by
    let Uf : Finset GroupG1 := Finset.univ.filter fun γ₁ : GroupG1 ↦ (γ₁, γ₂) ∈ T
    have hUf_card : Uf.card = (T.filter fun g : GroupG q ↦ g.2 = γ₂).card := by
      refine Finset.card_bij (fun γ₁ _ ↦ (γ₁, γ₂)) ?_ ?_ ?_
      · intro γ₁ hγ₁
        rw [Finset.mem_filter] at hγ₁ ⊢
        exact ⟨hγ₁.2, rfl⟩
      · intro a _ b _ h; exact (Prod.mk.inj h).1
      · rintro ⟨γ₁, γ₂'⟩ hg
        rw [Finset.mem_filter] at hg
        rcases hg with ⟨hT, rfl⟩
        exact ⟨γ₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩, rfl⟩
    have hU_pw : (Uf : Set GroupG1).Pairwise fun x y ↦ x - y ∉ nonRootSetE := by
      intro x hx y hy hxy
      have hxS : charG q x γ₂ ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2
      have hyS : charG q y γ₂ ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).2
      have hne : charG q x γ₂ ≠ charG q y γ₂ := fun hEq ↦
        hxy (Prod.mk.inj (charG_injective q hEq)).1
      have horth := hS hxS hyS hne
      dsimp only at horth
      rw [← charG_sub, sub_self] at horth
      exact not_mem_nonRootSetE_of_fourierTransform_kolountzakisMatolcsiA_eq_zero hq horth
    have hlt := ncard_lt_of_pairwise_not_mem_nonRootSetE hU_pw
    rw [Set.ncard_coe_finset] at hlt
    omega
  have hpart : T.card = ∑ γ₂ : GroupG2 q, (T.filter fun g : GroupG q ↦ g.2 = γ₂).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  have hsum_le :
      (∑ γ₂ : GroupG2 q, (T.filter fun g : GroupG q ↦ g.2 = γ₂).card) ≤
        ∑ _γ₂ : GroupG2 q, (6 ^ 4 - 1) :=
    Finset.sum_le_sum fun γ₂ _ ↦ hfiber γ₂
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hsum_le
  rw [hS_card, hpart]
  have hq1 : 1 ≤ q := by omega
  have hmul_le : q * (6 ^ 4 - 1) ≤ 6 ^ 4 * q - 1 := by
    have : q * (6 ^ 4 - 1) + q = 6 ^ 4 * q := by
      calc
        q * (6 ^ 4 - 1) + q = q * (6 ^ 4 - 1 + 1) := by ring
        _ = q * 6 ^ 4 := by rfl
        _ = 6 ^ 4 * q := mul_comm _ _
    omega
  exact le_trans hsum_le hmul_le

/-- For prime $q \ge 120$, the tile $A \subset G = \mathbb{Z}_6^5 \times \mathbb{Z}_q$ is not
spectral (`main.tex:215, 379, 383`, `[tnos]`). -/
theorem not_isSpectral_kolountzakisMatolcsiA {q : ℕ} [Fact q.Prime] (hq : 120 ≤ q) :
    ¬ IsSpectral (kolountzakisMatolcsiA q) := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  rw [isSpectral_iff]
  rintro ⟨S, hS⟩
  rw [isSpectrum_iff] at hS
  rcases hS with ⟨_, hScard, hSorth⟩
  have hle := ncard_le_of_isPairwiseOrthogonalOn_kolountzakisMatolcsiA hq hSorth
  rw [hScard, ncard_kolountzakisMatolcsiA q] at hle
  omega

end Papers.arxiv_2410_04948
