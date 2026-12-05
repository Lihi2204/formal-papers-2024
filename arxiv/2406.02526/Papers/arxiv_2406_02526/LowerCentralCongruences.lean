module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. S. Podkorytov, "Homotopy similarity of
   maps. Maps of the circle", arXiv:2406.02526, https://arxiv.org/abs/2406.02526. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02526.MalcevBasis

import Mathlib.Tactic.Ring

/-!
# Cultural Immersions, Coordinate Multiplication, and Exponentiation on $\mathscr{N}$

This module formalizes §7 (Lemmas 7.1–7.3) of Part II of S. S. Podkorytov, *Homotopy similarity of
maps. Maps of the circle* (`arXiv:2406.02526`), under standard Lean axioms.

## Main declarations

- `malcevTailWeights`, `malcevHead`, `malcevTail`, `malcevIntTail`: weighted tail coordinate
  sequences $(s_j, \dots, s_{q-1})$ and head/tail projections $\mathrm{p}, \mathrm{r}$.
- `malcevJetMap`: composition $\eta^j = \rho|_{\mathscr{N}^j} \circ \beta^j :
  \mathbb{Z}^{q-j}_{s_j\dots s_{q-1}} \to \mathscr{U}$, proved to be a cultural immersion
  (`isCulturalImmersion_malcevJetMap`).
- `malcevTailMul`, `malcevTailMulRat`: coordinate multiplication
  $m^j : \mathbb{Z}^{q-j} \times \mathbb{Z}^{q-j} \to \mathbb{Z}^{q-j}$ and its rational
  polynomial extension $\hat{m}^j$ (`isCulturalMorphism_malcevTailMul`,
  `existsUnique_malcevTailMulRat`).
- `malcevTailPow`, `malcevTailPowRat`: coordinate exponentiation
  $e^j_h : \mathbb{Z}_{s_j} \to \mathbb{Z}^{q-j}$ for $h \in \mathscr{N}^j$ and its rational
  extension $\hat{e}^j_h$ (`isCulturalMorphism_malcevTailPow`, `existsUnique_malcevTailPowRat`).

## Source correspondence

- §7 (lines 1320–1642 of `sim-1.tex`): Lemmas 7.1, 7.2, 7.3.

## Formalization Notes

None.
-/

@[expose] public section

open Subgroup

namespace Papers.arxiv_2406_02526

/-! ### 1. Tail Weights, Projections $\mathrm{p}, \mathrm{r}$, and Lemma 7.1 ($\eta^j$) -/

section Lemma71

/-- Weight sequence $(s_j, \dots, s_{q-1})$ of length $q - j$. -/
noncomputable def malcevTailWeights (n r j : ℕ) : Fin (malcevRank n r - j) → ℕ :=
  fun i ↦ malcevWeight n r ⟨j + i.val, by omega⟩

theorem malcevTailWeights_zero_eq {n r j : ℕ} (hj : j < malcevRank n r) :
    malcevTailWeights n r j ⟨0, Nat.sub_pos_of_lt hj⟩ = malcevWeight n r ⟨j, hj⟩ := by
  dsimp [malcevTailWeights]

theorem malcevTailWeights_eq_cons {n r j : ℕ} (hj : j < malcevRank n r) :
    malcevTailWeights n r j ∘
        Fin.cast (show (malcevRank n r - (j + 1)) + 1 = malcevRank n r - j by omega) =
      Fin.cons (malcevWeight n r ⟨j, hj⟩) (malcevTailWeights n r (j + 1)) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · change malcevWeight n r ⟨j + 0, _⟩ = malcevWeight n r ⟨j, hj⟩
    congr 2
  · intro k
    change malcevWeight n r ⟨j + (k.val + 1), _⟩ = malcevWeight n r ⟨(j + 1) + k.val, _⟩
    congr 2; omega

/-- Head projection $\mathrm{p} : \mathbb{Q}^{q-j} \to \mathbb{Q}$ for $j < q$. -/
def malcevHead {n r j : ℕ} (hj : j < malcevRank n r) (x : Fin (malcevRank n r - j) → ℚ) : ℚ :=
  x ⟨0, Nat.sub_pos_of_lt hj⟩

/-- Tail projection $\mathrm{r} : \mathbb{Q}^{q-j} \to \mathbb{Q}^{q-j-1}$. -/
def malcevTail {n r j : ℕ} (x : Fin (malcevRank n r - j) → ℚ) :
    Fin (malcevRank n r - (j + 1)) → ℚ :=
  fun i ↦ x ⟨i.val + 1, by omega⟩

/-- Integer tail projection $\mathrm{r} : \mathbb{Z}^{q-j} \to \mathbb{Z}^{q-j-1}$. -/
def malcevIntTail {n r j : ℕ} (x : Fin (malcevRank n r - j) → ℤ) :
    Fin (malcevRank n r - (j + 1)) → ℤ :=
  fun i ↦ x ⟨i.val + 1, by omega⟩

theorem isCulturalMorphism_malcevHead {n r j : ℕ} (hj : j < malcevRank n r) :
    IsCulturalMorphism (ratWeightedCulture (malcevTailWeights n r j))
      (ratSingleCulture (malcevWeight n r ⟨j, hj⟩)) (malcevHead hj) := by
  rw [isCulturalMorphism_into_ratSingleCulture_iff]
  have hmem := ratCoord_mem (malcevTailWeights n r j) ⟨0, Nat.sub_pos_of_lt hj⟩
  rwa [malcevTailWeights_zero_eq hj] at hmem

theorem isCulturalMorphism_malcevTail {n r j : ℕ} :
    IsCulturalMorphism (ratWeightedCulture (malcevTailWeights n r j))
      (ratWeightedCulture (malcevTailWeights n r (j + 1))) malcevTail := by
  rw [isCulturalMorphism_into_ratWeightedCulture_iff]; intro i
  have hmem := ratCoord_mem (malcevTailWeights n r j) ⟨i.val + 1, by omega⟩
  have hw : malcevTailWeights n r j ⟨i.val + 1, by omega⟩ = malcevTailWeights n r (j + 1) i := by
    dsimp [malcevTailWeights]; congr 2; omega
  rwa [hw] at hmem

theorem isCulturalMorphism_malcevCons_rat {n r j : ℕ} (hj : j < malcevRank n r) :
    IsCulturalMorphism
      ((ratSingleCulture (malcevWeight n r ⟨j, hj⟩)).prod
        (ratWeightedCulture (malcevTailWeights n r (j + 1))))
      (ratWeightedCulture (malcevTailWeights n r j))
      (fun p i ↦ if hi : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩) := by
  rw [isCulturalMorphism_into_ratWeightedCulture_iff]; intro i
  rcases eq_or_ne i.val 0 with hi0 | hi_ne
  · have hieq : i = ⟨0, Nat.sub_pos_of_lt hj⟩ := Fin.ext hi0
    subst hieq
    rw [malcevTailWeights_zero_eq hj]
    exact (isCulturalMorphism_into_ratSingleCulture_iff _ _ _).mp
      (isCulturalMorphism_fst (ratSingleCulture (malcevWeight n r ⟨j, hj⟩))
        (ratWeightedCulture (malcevTailWeights n r (j + 1))))
  · have hfn : (fun p : ℚ × (Fin (malcevRank n r - (j + 1)) → ℚ) ↦
          if hi : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩) =
        (fun y : Fin (malcevRank n r - (j + 1)) → ℚ ↦ y ⟨i.val - 1, by omega⟩) ∘ Prod.snd := by
      ext p; simp [hi_ne]
    rw [hfn]
    have hw : malcevTailWeights n r j i = malcevTailWeights n r (j + 1) ⟨i.val - 1, by omega⟩ := by
      dsimp [malcevTailWeights]; congr 2; omega
    rw [hw]
    exact (isCulturalMorphism_into_ratWeightedCulture_iff _ _ _).mp
      (isCulturalMorphism_snd (ratSingleCulture (malcevWeight n r ⟨j, hj⟩))
        (ratWeightedCulture (malcevTailWeights n r (j + 1)))) ⟨i.val - 1, by omega⟩

/-- The map $\eta^j = \rho \circ \beta^j : \mathbb{Z}^{q-j}_{s_j\dots s_{q-1}} \to \mathscr{U}$. -/
noncomputable def malcevJetMap (n r j : ℕ) (x : Fin (malcevRank n r - j) → ℤ) : JetGroup n r :=
  magnusHom n r (malcevTailCoord n r j x)

theorem malcevJetMap_eq_mul_succ {n r j : ℕ} (hj : j < malcevRank n r)
    (x : Fin (malcevRank n r - j) → ℤ) :
    malcevJetMap n r j x =
      magnusHom n r (malcevBasisElem n r ⟨j, hj⟩) ^ x ⟨0, Nat.sub_pos_of_lt hj⟩ *
        malcevJetMap n r (j + 1) (malcevIntTail x) := by
  rw [malcevJetMap, malcevTailCoord_eq_mul_succ hj x, map_mul, map_zpow]; rfl

/-- For any $\mathbb{Q}$-linear functional $F : \boldsymbol{A}_s \to_{\mathbb{Q}} \mathbb{Q}$,
$F! : \mathscr{U} \to \mathbb{Q}_s$ given by $u \mapsto F(\mathrm{pr}_s(u - 1))$ is a cultural
morphism. -/
theorem isCulturalMorphism_jetFunctional (n r s : ℕ) (hs1 : 1 ≤ s) (hsr : s ≤ r)
    (F : freeAlgHomogeneous n s →ₗ[ℚ] ℚ) :
    IsCulturalMorphism (jetCulture n r) (ratSingleCulture s)
      (fun u : JetGroup n r ↦ F (jetLeadingPart n r s hsr u)) := by
  rw [isCulturalMorphism_into_ratSingleCulture_iff]
  have heq : (fun u : JetGroup n r ↦ F (jetLeadingPart n r s hsr u)) =
      ∑ f : Fin s → Fin n,
        F ⟨freeAlgWord ℚ (wordOfTuple f), word_mem_freeAlgHomogeneous (length_wordOfTuple f)⟩ •
          (fun u : JetGroup n r ↦
            truncWordCoeff n r (wordOfTuple f) (by simpa using hsr) (u.val - 1)) := by
    ext u
    rw [jetLeadingPart_def, truncHomogeneousProj_apply, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [heq]; refine sum_mem fun f _ ↦ ?_
  refine Submodule.smul_mem _ _ ?_
  have hlen1 : 1 ≤ (wordOfTuple f).toList.length := by
    rw [length_wordOfTuple]; exact hs1
  have hlenr : (wordOfTuple f).toList.length ≤ r := by
    rw [length_wordOfTuple]; exact hsr
  have hsub : (fun u : JetGroup n r ↦
        truncWordCoeff n r (wordOfTuple f) (by simpa using hsr) (u.val - 1)) =
      (fun u : JetGroup n r ↦ truncWordCoeff n r (wordOfTuple f) hlenr u.val) := by
    ext u
    have hconst0 : truncWordCoeff n r (wordOfTuple f) hlenr 1 = 0 := by
      rw [truncWordCoeff_one]
      have hne : (wordOfTuple f).toList ≠ [] := by
        intro h; have hl := congrArg List.length h; simp at hl; omega
      exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
    rw [map_sub, hconst0, sub_zero]
  rw [hsub]
  have hmem := truncWordCoeff_mem_jetCulture (wordOfTuple f) hlen1 hlenr
  simpa [length_wordOfTuple] using hmem

private lemma jetLeadingPart_malcevJetMap_eq {n r j : ℕ} (hj : j < malcevRank n r)
    (x : Fin (malcevRank n r - j) → ℤ) :
    let s := malcevWeight n r ⟨j, hj⟩
    have hs := malcevWeight_mem_Icc ⟨j, hj⟩
    (jetLeadingPart n r s hs.2 (malcevJetMap n r j x)).1 =
      ∑ k : Fin (malcevRank n r - j),
        if malcevWeight n r ⟨j + k.val, by omega⟩ = s then
          (x k : ℚ) • (malcevBasisLeadingPart n r ⟨j + k.val, by omega⟩).1
        else 0 := by
  intro s hs
  suffices hrec : ∀ (d j : ℕ) (_ : malcevRank n r - j = d) (hj : j < malcevRank n r)
      (_ : s ≤ malcevWeight n r ⟨j, hj⟩) (x : Fin (malcevRank n r - j) → ℤ),
      (jetLeadingPart n r s hs.2 (malcevJetMap n r j x)).1 =
        ∑ k : Fin (malcevRank n r - j),
          if malcevWeight n r ⟨j + k.val, by omega⟩ = s then
            (x k : ℚ) • (malcevBasisLeadingPart n r ⟨j + k.val, by omega⟩).1
          else 0 from
    hrec (malcevRank n r - j) j rfl hj le_rfl x
  intro d
  induction d with
  | zero => intro j hd hj; omega
  | succ d ih =>
    intro j hd hj hsw x
    let j₀ : Fin (malcevRank n r) := ⟨j, hj⟩
    have hbj_lcs_j : malcevBasisElem n r j₀ ∈ freeNilpotentLCS n r (malcevWeight n r j₀) :=
      malcevBasisElem_mem_lcs n r j₀
    have hbj_lcs_s : malcevBasisElem n r j₀ ∈ freeNilpotentLCS n r s :=
      freeNilpotentLCS_antitone n r hsw hbj_lcs_j
    have hbj_s : magnusHom n r (malcevBasisElem n r j₀) ∈ jetFiltration n r s :=
      (magnus_preimage_jetFiltration n r s _).mpr hbj_lcs_s
    have hpow_mem : magnusHom n r (malcevBasisElem n r j₀) ^ x ⟨0, Nat.sub_pos_of_lt hj⟩ ∈
        jetFiltration n r s := zpow_mem hbj_s _
    have htail_mem : malcevJetMap n r (j + 1) (malcevIntTail x) ∈ jetFiltration n r s := by
      rw [malcevJetMap, magnus_preimage_jetFiltration]
      have hm := malcevTailCoord_mem n r (j + 1) (malcevIntTail x)
      by_cases hj1 : j + 1 < malcevRank n r
      · exact freeNilpotentLCS_antitone n r
          (le_trans hsw (malcevWeight_mono (Fin.mk_le_mk.mpr (Nat.le_succ j))))
          (malcevFiltration_le_lcs hj1 hm)
      · rw [malcevFiltration_ge n r (not_lt.mp hj1), Subgroup.mem_bot] at hm
        rw [hm]; exact one_mem _
    have hmul_lead : (jetLeadingPart n r s hs.2 (malcevJetMap n r j x)).1 =
        (x ⟨0, Nat.sub_pos_of_lt hj⟩ : ℚ) •
            (jetLeadingPart n r s hs.2 (magnusHom n r (malcevBasisElem n r j₀))).1 +
          (jetLeadingPart n r s hs.2 (malcevJetMap n r (j + 1) (malcevIntTail x))).1 := by
      rw [malcevJetMap_eq_mul_succ hj x, jetLeadingPart_mul_of_mem hs.1 hs.2 hpow_mem htail_mem,
        jetLeadingPart_zpow_of_mem hs.1 hs.2 hbj_s, Submodule.coe_add, Submodule.coe_smul_of_tower]
    rw [hmul_lead]
    have htail_sum :
        (jetLeadingPart n r s hs.2 (malcevJetMap n r (j + 1) (malcevIntTail x))).1 =
          ∑ k : Fin (malcevRank n r - (j + 1)),
            if malcevWeight n r ⟨(j + 1) + k.val, by omega⟩ = s then
              (x ⟨k.val + 1, by omega⟩ : ℚ) •
                (malcevBasisLeadingPart n r ⟨(j + 1) + k.val, by omega⟩).1
            else 0 := by
      by_cases hj1 : j + 1 < malcevRank n r
      · have hsw1 : s ≤ malcevWeight n r ⟨j + 1, hj1⟩ :=
          le_trans hsw (malcevWeight_mono (Fin.mk_le_mk.mpr (Nat.le_succ j)))
        exact ih (j + 1) (by omega) hj1 hsw1 (malcevIntTail x)
      · have hm0 : malcevRank n r - (j + 1) = 0 := by omega
        have hbot : malcevTailCoord n r (j + 1) (malcevIntTail x) = 1 := by
          have := malcevTailCoord_mem n r (j + 1) (malcevIntTail x)
          rw [malcevFiltration_ge n r (not_lt.mp hj1), Subgroup.mem_bot] at this
          exact this
        rw [malcevJetMap, hbot, map_one, jetLeadingPart_one, Submodule.coe_zero, eq_comm]
        exact Finset.sum_eq_zero fun k _ ↦ Fin.elim0 (Fin.cast hm0 k)
    rw [htail_sum]
    have hhead_term :
        (x ⟨0, Nat.sub_pos_of_lt hj⟩ : ℚ) •
            (jetLeadingPart n r s hs.2 (magnusHom n r (malcevBasisElem n r j₀))).1 =
          if malcevWeight n r ⟨j + 0, by omega⟩ = s then
            (x ⟨0, Nat.sub_pos_of_lt hj⟩ : ℚ) • (malcevBasisLeadingPart n r ⟨j + 0, by omega⟩).1
          else 0 := by
      rcases eq_or_lt_of_le hsw with hweq | hwlt
      · have hweq' : malcevWeight n r ⟨j + 0, by omega⟩ = s := by simpa [j₀] using hweq.symm
        rw [ite_eq_left_iff.mpr fun h ↦ (h hweq').elim]
        congr 1
        rw [malcevBasisLeadingPart_def]
        have hcongr : ∀ (s₁ s₂ : ℕ) (hs₁ : 1 ≤ s₁) (hsr₁ : s₁ ≤ r) (hsr₂ : s₂ ≤ r)
            (hseq : s₁ = s₂) (h₁ : ↥(freeNilpotentLCS n r s₁))
            (h₂ : malcevBasisElem n r j₀ = h₁.1),
            (jetLeadingPart n r s₂ hsr₂ (magnusHom n r (malcevBasisElem n r j₀))).1 =
              (Multiplicative.toAdd (magnusGradedHom n r s₁ hs₁ hsr₁
                (QuotientGroup.mk h₁))).1 := by
          rintro _ _ _ _ _ rfl h₁ h₂
          rw [toAdd_magnusGradedHom_mk, h₂]
        exact hcongr (malcevWeight n r ⟨j + 0, by omega⟩) s
          (malcevWeight_mem_Icc _).1 (malcevWeight_mem_Icc _).2 hs.2 hweq'
          ⟨malcevBasisElem n r ⟨j + 0, by omega⟩, malcevBasisElem_mem_lcs n r _⟩
          (by congr 2)
      · have hne' : malcevWeight n r ⟨j + 0, by omega⟩ ≠ s := by
          simpa [j₀] using hwlt.ne'
        rw [ite_eq_right_iff.mpr fun h ↦ (hne' h).elim]
        have hbj_succ : magnusHom n r (malcevBasisElem n r j₀) ∈ jetFiltration n r (s + 1) := by
          rw [magnus_preimage_jetFiltration]
          exact freeNilpotentLCS_antitone n r hwlt hbj_lcs_j
        have hlead0 : jetLeadingPart n r s hs.2 (magnusHom n r (malcevBasisElem n r j₀)) = 0 :=
          (jetLeadingPart_eq_zero_iff_mem_succ hs.2 hbj_s).mpr hbj_succ
        rw [hlead0, Submodule.coe_zero, smul_zero]
    rw [hhead_term]
    let e : Fin ((malcevRank n r - (j + 1)) + 1) ≃ Fin (malcevRank n r - j) :=
      finCongr (by omega)
    have hsum_eq := Fintype.sum_equiv e
      (fun k : Fin ((malcevRank n r - (j + 1)) + 1) ↦
        if malcevWeight n r ⟨j + k.val, by omega⟩ = s then
          (x (e k) : ℚ) • (malcevBasisLeadingPart n r ⟨j + k.val, by omega⟩).1
        else 0)
      (fun k : Fin (malcevRank n r - j) ↦
        if malcevWeight n r ⟨j + k.val, by omega⟩ = s then
          (x k : ℚ) • (malcevBasisLeadingPart n r ⟨j + k.val, by omega⟩).1
        else 0) (fun k ↦ by dsimp [e]; simp)
    rw [eq_comm, ← hsum_eq, Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k _ ↦ ?_)
    · have hidx0 : (⟨j + ((0 : Fin ((malcevRank n r - (j + 1)) + 1))).val,
            by omega⟩ : Fin (malcevRank n r)) = ⟨j + 0, hj⟩ := Fin.ext (by simp)
      have he0 : e 0 = ⟨0, Nat.sub_pos_of_lt hj⟩ := Fin.ext (by simp [e])
      change (if malcevWeight n r ⟨j + ((0 : Fin ((malcevRank n r - (j + 1)) + 1))).val,
            by omega⟩ = s then
          (x (e 0) : ℚ) •
            (malcevBasisLeadingPart n r ⟨j + ((0 : Fin ((malcevRank n r - (j + 1)) + 1))).val,
              by omega⟩).1
        else 0) =
        if malcevWeight n r ⟨j + 0, hj⟩ = s then
          (x ⟨0, Nat.sub_pos_of_lt hj⟩ : ℚ) • (malcevBasisLeadingPart n r ⟨j + 0, hj⟩).1
        else 0
      rw [hidx0, he0]
    · have hidx : (⟨j + (k.val + 1), by omega⟩ : Fin (malcevRank n r)) =
          ⟨(j + 1) + k.val, by omega⟩ := Fin.ext (by dsimp; omega)
      have hcast_eq : (e k.succ : Fin (malcevRank n r - j)) =
          ⟨k.val + 1, by omega⟩ := Fin.ext (by simp [e])
      change (if malcevWeight n r ⟨j + (k.val + 1), by omega⟩ = s then
          (x (e k.succ) : ℚ) •
            (malcevBasisLeadingPart n r ⟨j + (k.val + 1), by omega⟩).1
        else 0) =
        if malcevWeight n r ⟨(j + 1) + k.val, by omega⟩ = s then
          (x ⟨k.val + 1, by omega⟩ : ℚ) •
            (malcevBasisLeadingPart n r ⟨(j + 1) + k.val, by omega⟩).1
        else 0
      rw [hidx, hcast_eq]

/-- The composition $\eta^j = \rho|_{\mathscr{N}^j} \circ \beta^j :
\mathbb{Z}^{q-j}_{s_j\dots s_{q-1}} \to \mathscr{U}$ is a cultural immersion for every $j \le q$. -/
theorem isCulturalImmersion_malcevJetMap (n r j : ℕ) :
    IsCulturalImmersion (intWeightedCulture (malcevTailWeights n r j)) (jetCulture n r)
      (malcevJetMap n r j) := by
  suffices hrec : ∀ (d j : ℕ) (_ : malcevRank n r - j = d),
      ∃ θ : JetGroup n r → (Fin (malcevRank n r - j) → ℚ),
        IsCulturalMorphism (intWeightedCulture (malcevTailWeights n r j)) (jetCulture n r)
          (malcevJetMap n r j) ∧
        IsCulturalMorphism (jetCulture n r) (ratWeightedCulture (malcevTailWeights n r j)) θ ∧
        θ ∘ malcevJetMap n r j = intToRatVec by
    obtain ⟨θ, hη, hθ, hcomp⟩ := hrec (malcevRank n r - j) j rfl
    exact isCulturalImmersion_of_comp_eq_intToRatVec hη hθ hcomp
  intro d
  induction d with
  | zero =>
    intro j hd
    have hge : malcevRank n r ≤ j := by omega
    have hbot : malcevFiltration n r j = ⊥ := malcevFiltration_ge n r hge
    have hm_zero : malcevRank n r - j = 0 := hd
    let θ : JetGroup n r → (Fin (malcevRank n r - j) → ℚ) :=
      fun _ i ↦ Fin.elim0 (Fin.cast hm_zero i)
    refine ⟨θ, ?_, ?_, ?_⟩
    · have hconst : malcevJetMap n r j = fun _ ↦ 1 := by
        ext x
        have hmem := malcevTailCoord_mem n r j x
        rw [hbot, Subgroup.mem_bot] at hmem
        exact congrArg JetGroup.val (by
          change magnusHom n r (malcevTailCoord n r j x) = 1
          rw [hmem, map_one])
      rw [hconst]
      exact isCulturalMorphism_const _ _ _
    · rw [isCulturalMorphism_into_ratWeightedCulture_iff]
      intro i; exact Fin.elim0 (Fin.cast hm_zero i)
    · ext x i; exact Fin.elim0 (Fin.cast hm_zero i)
  | succ d ih =>
    intro j hd
    have hj : j < malcevRank n r := by omega
    obtain ⟨θ₁, hη₁, hθ₁, hcomp₁⟩ := ih (j + 1) (by omega)
    let j₀ : Fin (malcevRank n r) := ⟨j, hj⟩
    let s := malcevWeight n r j₀
    have hs := malcevWeight_mem_Icc j₀
    have hbj_mem : magnusHom n r (malcevBasisElem n r j₀) ∈ jetFiltration n r s :=
      magnusHom_maps_lcs_to_jetFiltration n r s _ (malcevBasisElem_mem_lcs n r j₀)
    have hη : IsCulturalMorphism (intWeightedCulture (malcevTailWeights n r j)) (jetCulture n r)
        (malcevJetMap n r j) := by
      let headInt : (Fin (malcevRank n r - j) → ℤ) → ℤ := fun x ↦ x ⟨0, Nat.sub_pos_of_lt hj⟩
      have hheadInt : IsCulturalMorphism (intWeightedCulture (malcevTailWeights n r j))
          (intSingleCulture s) headInt := by
        rw [isCulturalMorphism_into_intSingleCulture_iff]
        have hmem := intCoord_mem (malcevTailWeights n r j) ⟨0, Nat.sub_pos_of_lt hj⟩
        rwa [malcevTailWeights_zero_eq hj] at hmem
      have htailInt : IsCulturalMorphism (intWeightedCulture (malcevTailWeights n r j))
          (intWeightedCulture (malcevTailWeights n r (j + 1))) malcevIntTail := by
        rw [isCulturalMorphism_into_intWeightedCulture_iff]; intro i
        have hmem := intCoord_mem (malcevTailWeights n r j) ⟨i.val + 1, by omega⟩
        have hw : malcevTailWeights n r j ⟨i.val + 1, by omega⟩ =
            malcevTailWeights n r (j + 1) i := by
          dsimp [malcevTailWeights]; congr 2; omega
        rwa [hw] at hmem
      have hprod : IsCulturalMorphism (intWeightedCulture (malcevTailWeights n r j))
          ((jetCulture n r).prod (jetCulture n r))
          (fun x ↦ (magnusHom n r (malcevBasisElem n r j₀) ^ headInt x,
            malcevJetMap n r (j + 1) (malcevIntTail x))) :=
        ((isCulturalMorphism_jetZPow hbj_mem).comp hheadInt).prodMk (hη₁.comp htailInt)
      have hcomp_mul : malcevJetMap n r j =
          (fun p : JetGroup n r × JetGroup n r ↦ p.1 * p.2) ∘
            fun x ↦ (magnusHom n r (malcevBasisElem n r j₀) ^ headInt x,
              malcevJetMap n r (j + 1) (malcevIntTail x)) :=
        funext fun x ↦ malcevJetMap_eq_mul_succ hj x
      rw [hcomp_mul]
      exact (isCulturalMorphism_jetMul n r).comp hprod
    obtain ⟨φ, hφ⟩ := exists_dual_functional_malcevBasis n r j₀
    let Ehat := jetRatPow (magnusHom n r (malcevBasisElem n r j₀))
    have hEhat : IsCulturalMorphism (ratSingleCulture s) (jetCulture n r) Ehat :=
      isCulturalMorphism_jetRatPow hbj_mem
    let φ_bang : JetGroup n r → ℚ := fun u ↦ φ (jetLeadingPart n r s hs.2 u)
    have hφ_bang : IsCulturalMorphism (jetCulture n r) (ratSingleCulture s) φ_bang :=
      isCulturalMorphism_jetFunctional n r s hs.1 hs.2 φ
    let L : JetGroup n r → JetGroup n r := fun u ↦ Ehat (-φ_bang u)
    have hL : IsCulturalMorphism (jetCulture n r) (jetCulture n r) L :=
      hEhat.comp ((isCulturalMorphism_into_ratSingleCulture_iff _ s _).mpr <| by
        have hneg : (fun u : JetGroup n r ↦ -φ_bang u) = (-1 : ℚ) • φ_bang := by ext; simp
        rw [hneg]
        exact ((jetCulture n r).submodule s).smul_mem (-1)
          ((isCulturalMorphism_into_ratSingleCulture_iff _ s _).mp hφ_bang))
    let θ' : JetGroup n r → (Fin (malcevRank n r - (j + 1)) → ℚ) :=
      fun u ↦ θ₁ (L u * u)
    have hθ' : IsCulturalMorphism (jetCulture n r)
        (ratWeightedCulture (malcevTailWeights n r (j + 1))) θ' :=
      hθ₁.comp ((isCulturalMorphism_jetMul n r).comp (hL.prodMk (isCulturalMorphism_id _)))
    let θ : JetGroup n r → (Fin (malcevRank n r - j) → ℚ) := fun u i ↦
      if hi : i.val = 0 then φ_bang u else θ' u ⟨i.val - 1, by omega⟩
    have hθ : IsCulturalMorphism (jetCulture n r)
        (ratWeightedCulture (malcevTailWeights n r j)) θ :=
      (isCulturalMorphism_malcevCons_rat hj).comp (hφ_bang.prodMk hθ')
    have hφ_eval : ∀ x : Fin (malcevRank n r - j) → ℤ,
        φ_bang (malcevJetMap n r j x) = (x ⟨0, Nat.sub_pos_of_lt hj⟩ : ℚ) := fun x ↦ by
      dsimp only [φ_bang]
      let g : Fin (malcevRank n r - j) → freeAlgHomogeneous n s := fun k ↦
        if hwk : malcevWeight n r ⟨j + k.val, by omega⟩ = s then
          (x k : ℚ) • ⟨(malcevBasisLeadingPart n r ⟨j + k.val, by omega⟩).1,
            malcevBasisLeadingPart_mem _ hwk⟩
        else 0
      have hsum_eq : jetLeadingPart n r s hs.2 (malcevJetMap n r j x) =
          ∑ k : Fin (malcevRank n r - j), g k := by
        ext1
        rw [jetLeadingPart_malcevJetMap_eq hj x, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [g]; split_ifs <;> simp
      rw [hsum_eq, map_sum]
      let k0 : Fin (malcevRank n r - j) := ⟨0, Nat.sub_pos_of_lt hj⟩
      rw [Finset.sum_eq_single k0]
      · have hwk0 : malcevWeight n r ⟨j + k0.val, by omega⟩ = s := by
          change malcevWeight n r ⟨j + 0, _⟩ = malcevWeight n r ⟨j, hj⟩
          congr 2
        have hg0 : g k0 = (x k0 : ℚ) • ⟨(malcevBasisLeadingPart n r ⟨j + k0.val, by omega⟩).1,
            malcevBasisLeadingPart_mem _ hwk0⟩ := by
          dsimp [g]; split_ifs with hwk_abs
          · rfl
          · exact (hwk_abs hwk0).elim
        rw [hg0, map_smul, smul_eq_mul]
        have heq0 : (⟨j + k0.val, by omega⟩ : Fin (malcevRank n r)) = j₀ :=
          Fin.ext (by dsimp [k0, j₀])
        have hph := hφ ⟨j + k0.val, by omega⟩ hwk0
        have hph1 : φ ⟨(malcevBasisLeadingPart n r ⟨j + k0.val, by omega⟩).1,
            malcevBasisLeadingPart_mem _ hwk0⟩ = 1 := by
          rw [hph, ite_eq_left_iff]; intro h; exact (h heq0).elim
        rw [hph1, mul_one]
      · intro k _ hkk0
        dsimp [g]
        split_ifs with hwk
        · change φ ((x k : ℚ) • ⟨(malcevBasisLeadingPart n r ⟨j + k.val, by omega⟩).1,
            malcevBasisLeadingPart_mem _ hwk⟩) = 0
          rw [map_smul, smul_eq_mul, hφ ⟨j + k.val, by omega⟩ hwk]
          have hne : (⟨j + k.val, by omega⟩ : Fin (malcevRank n r)) ≠ j₀ := fun heq ↦ hkk0 <|
            Fin.ext (by have := congrArg Fin.val heq; dsimp [j₀] at this; dsimp [k0]; omega)
          rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero]
        · exact map_zero φ
      · intro hnot; exact (hnot (Finset.mem_univ k0)).elim
    refine ⟨θ, hη, hθ, ?_⟩
    ext x i
    rcases eq_or_ne i.val 0 with hi0 | hi_ne
    · have hieq : i = ⟨0, Nat.sub_pos_of_lt hj⟩ := Fin.ext hi0
      subst hieq
      simp only [Function.comp_apply, θ, ↓reduceDIte, intToRatVec_apply]
      exact hφ_eval x
    · simp only [Function.comp_apply, θ, hi_ne, ↓reduceDIte, θ', L, hφ_eval, intToRatVec_apply]
      have hcast_neg : -(x ⟨0, Nat.sub_pos_of_lt hj⟩ : ℚ) =
          ((-x ⟨0, Nat.sub_pos_of_lt hj⟩ : ℤ) : ℚ) := by push_cast; rfl
      rw [hcast_neg]
      dsimp only [Ehat]
      rw [jetRatPow_intCast, malcevJetMap_eq_mul_succ hj x, zpow_neg, inv_mul_cancel_left]
      have heqv := congrFun (congrFun hcomp₁ (malcevIntTail x)) ⟨i.val - 1, by omega⟩
      rw [Function.comp_apply, intToRatVec_apply] at heqv
      refine heqv.trans ?_
      dsimp [malcevIntTail]; congr 2; ext1; dsimp; omega

end Lemma71

/-! ### 2. Multiplication and Exponentiation Polynomials (Lemmas 7.2 & 7.3) -/

section Lemmas72And73

/-- Tail-coordinate multiplication $m^j : \mathbb{Z}^{q-j} \times \mathbb{Z}^{q-j} \to
\mathbb{Z}^{q-j}$ satisfying $\beta^j(m^j(x, y)) = \beta^j(x)\,\beta^j(y)$. -/
noncomputable def malcevTailMul (n r j : ℕ) :
    (Fin (malcevRank n r - j) → ℤ) × (Fin (malcevRank n r - j) → ℤ) →
      (Fin (malcevRank n r - j) → ℤ) :=
  let e := Equiv.ofBijective _ (malcevTailCoord_bijective n r j)
  fun p ↦ e.symm ⟨malcevTailCoord n r j p.1 * malcevTailCoord n r j p.2,
    mul_mem (malcevTailCoord_mem n r j p.1) (malcevTailCoord_mem n r j p.2)⟩

theorem malcevTailCoord_malcevTailMul (n r j : ℕ)
    (x y : Fin (malcevRank n r - j) → ℤ) :
    malcevTailCoord n r j (malcevTailMul n r j (x, y)) =
      malcevTailCoord n r j x * malcevTailCoord n r j y := by
  let e := Equiv.ofBijective _ (malcevTailCoord_bijective n r j)
  exact congrArg Subtype.val (e.apply_symm_apply
    ⟨malcevTailCoord n r j x * malcevTailCoord n r j y,
      mul_mem (malcevTailCoord_mem n r j x) (malcevTailCoord_mem n r j y)⟩)

theorem malcevJetMap_malcevTailMul (n r j : ℕ) (x y : Fin (malcevRank n r - j) → ℤ) :
    malcevJetMap n r j (malcevTailMul n r j (x, y)) =
      malcevJetMap n r j x * malcevJetMap n r j y := by
  rw [malcevJetMap, malcevTailCoord_malcevTailMul, map_mul]; rfl

/-- Tail-coordinate multiplication $m^j$ is a cultural morphism
$\mathbb{Z}^{q-j}_{s_j\dots s_{q-1}} \times \mathbb{Z}^{q-j}_{s_j\dots s_{q-1}} \to
\mathbb{Z}^{q-j}_{s_j\dots s_{q-1}}$. -/
theorem isCulturalMorphism_malcevTailMul (n r j : ℕ) :
    IsCulturalMorphism
      ((intWeightedCulture (malcevTailWeights n r j)).prod
        (intWeightedCulture (malcevTailWeights n r j)))
      (intWeightedCulture (malcevTailWeights n r j))
      (malcevTailMul n r j) := by
  refine isCulturalMorphism_of_comp_isCulturalImmersion (isCulturalImmersion_malcevJetMap n r j) ?_
  have hcomp : malcevJetMap n r j ∘ malcevTailMul n r j =
      (fun p : JetGroup n r × JetGroup n r ↦ p.1 * p.2) ∘
        Prod.map (malcevJetMap n r j) (malcevJetMap n r j) := by
    ext ⟨x, y⟩; exact congrArg JetGroup.val (malcevJetMap_malcevTailMul n r j x y)
  rw [hcomp]
  exact (isCulturalMorphism_jetMul n r).comp
    ((isCulturalImmersion_malcevJetMap n r j).isCulturalMorphism.prodMap
      (isCulturalImmersion_malcevJetMap n r j).isCulturalMorphism)

/-- Unique extension $\hat{m}^j$ of $m^j$ to a cultural morphism
$\mathbb{Q}^{q-j}_{s_j\dots s_{q-1}} \times \mathbb{Q}^{q-j}_{s_j\dots s_{q-1}} \to
\mathbb{Q}^{q-j}_{s_j\dots s_{q-1}}$. -/
theorem existsUnique_malcevTailMulRat (n r j : ℕ) :
    ∃! mhat :
        (Fin (malcevRank n r - j) → ℚ) × (Fin (malcevRank n r - j) → ℚ) →
          (Fin (malcevRank n r - j) → ℚ),
      IsCulturalMorphism
        ((ratWeightedCulture (malcevTailWeights n r j)).prod
          (ratWeightedCulture (malcevTailWeights n r j)))
        (ratWeightedCulture (malcevTailWeights n r j)) mhat ∧
      ∀ x y : Fin (malcevRank n r - j) → ℤ,
        mhat (intToRatVec x, intToRatVec y) = intToRatVec (malcevTailMul n r j (x, y)) :=
  existsUnique_prodRatExtension_of_int (isCulturalMorphism_malcevTailMul n r j)

/-- Chosen rational multiplication polynomial map $\hat{m}^j$. -/
noncomputable def malcevTailMulRat (n r j : ℕ) :
    (Fin (malcevRank n r - j) → ℚ) × (Fin (malcevRank n r - j) → ℚ) →
      (Fin (malcevRank n r - j) → ℚ) :=
  Classical.choose (existsUnique_malcevTailMulRat n r j)

theorem isCulturalMorphism_malcevTailMulRat (n r j : ℕ) :
    IsCulturalMorphism
      ((ratWeightedCulture (malcevTailWeights n r j)).prod
        (ratWeightedCulture (malcevTailWeights n r j)))
      (ratWeightedCulture (malcevTailWeights n r j))
      (malcevTailMulRat n r j) :=
  (Classical.choose_spec (existsUnique_malcevTailMulRat n r j)).1.1

theorem malcevTailMulRat_int (n r j : ℕ) (x y : Fin (malcevRank n r - j) → ℤ) :
    malcevTailMulRat n r j (intToRatVec x, intToRatVec y) =
      intToRatVec (malcevTailMul n r j (x, y)) :=
  (Classical.choose_spec (existsUnique_malcevTailMulRat n r j)).1.2 x y

/-- Tail-coordinate exponentiation $e^j_h : \mathbb{Z}_{s_j} \to \mathbb{Z}^{q-j}$ for
$h \in \mathscr{N}^j$ ($j < q$), satisfying $\beta^j(e^j_h(x)) = h^x$. -/
noncomputable def malcevTailPow {n r j : ℕ} (_ : j < malcevRank n r)
    (h : ↥(malcevFiltration n r j)) (x : ℤ) : Fin (malcevRank n r - j) → ℤ :=
  (Equiv.ofBijective _ (malcevTailCoord_bijective n r j)).symm (h ^ x)

theorem malcevTailCoord_malcevTailPow {n r j : ℕ} (hj : j < malcevRank n r)
    (h : ↥(malcevFiltration n r j)) (x : ℤ) :
    malcevTailCoord n r j (malcevTailPow hj h x) = h.1 ^ x := by
  let e := Equiv.ofBijective _ (malcevTailCoord_bijective n r j)
  exact congrArg Subtype.val (e.apply_symm_apply (h ^ x))

theorem malcevJetMap_malcevTailPow {n r j : ℕ} (hj : j < malcevRank n r)
    (h : ↥(malcevFiltration n r j)) (x : ℤ) :
    malcevJetMap n r j (malcevTailPow hj h x) = magnusHom n r h.1 ^ x := by
  rw [malcevJetMap, malcevTailCoord_malcevTailPow hj h x, map_zpow]

/-- For $j < q$ and $h \in \mathscr{N}^j$, $e^j_h : \mathbb{Z}_{s_j} \to
\mathbb{Z}^{q-j}_{s_j\dots s_{q-1}}$ is a cultural morphism. -/
theorem isCulturalMorphism_malcevTailPow {n r j : ℕ} (hj : j < malcevRank n r)
    (h : ↥(malcevFiltration n r j)) :
    IsCulturalMorphism (intSingleCulture (malcevWeight n r ⟨j, hj⟩))
      (intWeightedCulture (malcevTailWeights n r j)) (malcevTailPow hj h) := by
  refine isCulturalMorphism_of_comp_isCulturalImmersion (isCulturalImmersion_malcevJetMap n r j) ?_
  have hcomp : malcevJetMap n r j ∘ malcevTailPow hj h = fun x : ℤ ↦ magnusHom n r h.1 ^ x :=
    funext fun x ↦ malcevJetMap_malcevTailPow hj h x
  rw [hcomp]
  have hh_lcs : h.1 ∈ freeNilpotentLCS n r (malcevWeight n r ⟨j, hj⟩) :=
    malcevFiltration_le_lcs hj h.2
  exact isCulturalMorphism_jetZPow
    (magnusHom_maps_lcs_to_jetFiltration n r (malcevWeight n r ⟨j, hj⟩) h.1 hh_lcs)

/-- Unique extension $\hat{e}^j_h$ of $e^j_h$ to a cultural morphism
$\mathbb{Q}_{s_j} \to \mathbb{Q}^{q-j}_{s_j\dots s_{q-1}}$. -/
theorem existsUnique_malcevTailPowRat {n r j : ℕ} (hj : j < malcevRank n r)
    (h : ↥(malcevFiltration n r j)) :
    ∃! ehat : ℚ → (Fin (malcevRank n r - j) → ℚ),
      IsCulturalMorphism (ratSingleCulture (malcevWeight n r ⟨j, hj⟩))
        (ratWeightedCulture (malcevTailWeights n r j)) ehat ∧
      ∀ z : ℤ, ehat (z : ℚ) = intToRatVec (malcevTailPow hj h z) :=
  existsUnique_singleRatExtension_of_int (isCulturalMorphism_malcevTailPow hj h)

/-- Chosen rational exponentiation polynomial map $\hat{e}^j_h$. -/
noncomputable def malcevTailPowRat {n r j : ℕ} (hj : j < malcevRank n r)
    (h : ↥(malcevFiltration n r j)) : ℚ → (Fin (malcevRank n r - j) → ℚ) :=
  Classical.choose (existsUnique_malcevTailPowRat hj h)

theorem isCulturalMorphism_malcevTailPowRat {n r j : ℕ} (hj : j < malcevRank n r)
    (h : ↥(malcevFiltration n r j)) :
    IsCulturalMorphism (ratSingleCulture (malcevWeight n r ⟨j, hj⟩))
      (ratWeightedCulture (malcevTailWeights n r j)) (malcevTailPowRat hj h) :=
  (Classical.choose_spec (existsUnique_malcevTailPowRat hj h)).1.1

theorem malcevTailPowRat_int {n r j : ℕ} (hj : j < malcevRank n r)
    (h : ↥(malcevFiltration n r j)) (z : ℤ) :
    malcevTailPowRat hj h (z : ℚ) = intToRatVec (malcevTailPow hj h z) :=
  (Classical.choose_spec (existsUnique_malcevTailPowRat hj h)).1.2 z

end Lemmas72And73

end Papers.arxiv_2406_02526
