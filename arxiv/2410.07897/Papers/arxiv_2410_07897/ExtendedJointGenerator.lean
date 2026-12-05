module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evagoras Stylianou, Vladimir Sidorenko,
   Christian Deppe, Holger Boche, "Minimal Trellises for non-Degenerate and Degenerate Decoding
   of Quantum Stabilizer Codes", arXiv:2410.07897 (v1), https://arxiv.org/abs/2410.07897v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07897.PauliStabilizer
public import Papers.arxiv_2410_07897.Trellis
public import Papers.arxiv_2410_07897.ShannonProduct
public import Papers.arxiv_2410_07897.MultiGoalTrellis

import Papers.arxiv_2410_07897.BCJRWolf
import Mathlib.Tactic

/-!
# Coset Joint Codes and Extended Generator Matrix `G^+`

Formalizes the subgroup/stabilizer coset joint codes `(H, H')` and `(N, S)` (Section 5.1, lines
788–795) and the extended generator matrix construction `G^+` (`eq:G(C+)`, `extension`, Section
5.2, lines 820–857) of Stylianou, Sidorenko, Deppe, and Boche (`arXiv:2410.07897v1`):
- `subgroupJointCode`, `stabilizerJointCode`, `isRectangularJointCode_subgroupJointCode`, and
  `jointCanonicalTrellis_stabilizer_isMinimal`: coset joint codes `(H, H')` and `(N, S)`.
- `singleX`, `extendPauliGenerator`, `extendPauliGenerator_eq_extendedJointCode`, and
  `prefixTrellis`: extended generator matrix `G^+`, identification with `extendedJointCode C`,
  and `n`-section prefix truncation.
-/

@[expose] public section

namespace Papers.arxiv_2410_07897

open Function

universe u u' v

/-! ## Local Definitional Boundary Lemmas -/

private lemma joinWord_lt {n : ℕ} {A : Fin n → Type v} (t : Fin (n + 1)) (p : PrefixWord A t)
    (f : SuffixWord A t) {i : Fin n} (h : i.1 < t.1) : joinWord t p f i = p ⟨i, h⟩ := by
  change ((if h' : i.1 < t.1 then p ⟨i, h'⟩ else f ⟨i, Nat.le_of_not_lt h'⟩) : A i) = _
  split_ifs; rfl

private lemma joinWord_ge {n : ℕ} {A : Fin n → Type v} (t : Fin (n + 1)) (p : PrefixWord A t)
    (f : SuffixWord A t) {i : Fin n} (h : ¬ i.1 < t.1) :
    joinWord t p f i = f ⟨i, Nat.le_of_not_lt h⟩ := by
  change ((if h' : i.1 < t.1 then p ⟨i, h'⟩ else f ⟨i, Nat.le_of_not_lt h'⟩) : A i) = _
  split_ifs; rfl

private lemma initWord_apply {n m : ℕ} {A : Fin n → Type v}
    (c' : (t : Fin (n + 1)) → extendedAlphabet A m t) (i : Fin n) :
    initWord c' i = extendedAlphabetCastSuccEquiv A m i (c' i.castSucc) := rfl

private lemma tailWord_apply {n m : ℕ} {A : Fin n → Type v}
    (c' : (t : Fin (n + 1)) → extendedAlphabet A m t) :
    tailWord c' = (extendedAlphabetLastEquiv A m (c' (Fin.last n))).down := rfl

/-! ## 1. Coset Joint Codes `(H, H')` and `(N, S)` (`sec:tdegen`) -/

section SubgroupJointCodes

/-- Joint code `(H, H')` of left cosets of `H'` inside `H ≤ (Fin n → B)`. -/
noncomputable def subgroupJointCode {n m : ℕ} {B : Type v} [Group B]
    {H' H : Subgroup (Fin n → B)} (_hsub : H' ≤ H)
    (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) : JointCode n (fun _ ↦ B) m :=
  fun i ↦ { w | ∃ h ∈ H', w = (Quotient.out (e i)).1 * h }

@[simp] theorem mem_subgroupJointCode_iff {n m : ℕ} {B : Type v} [Group B]
    {H' H : Subgroup (Fin n → B)} (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H))
    {i : Fin m} {w : Fin n → B} :
    w ∈ subgroupJointCode hsub e i ↔ ∃ h ∈ H', w = (Quotient.out (e i)).1 * h := Iff.rfl

theorem subgroupJointCode_rep_diff {n : ℕ} {B : Type v} [Group B]
    {H' H : Subgroup (Fin n → B)} {q : ↥H ⧸ H'.subgroupOf H} {r : Fin n → B} (hr : r ∈ H)
    (hmk : (QuotientGroup.mk ⟨r, hr⟩ : ↥H ⧸ H'.subgroupOf H) = q) :
    (Quotient.out q).1⁻¹ * r ∈ H' ∧ r⁻¹ * (Quotient.out q).1 ∈ H' :=
  let h1 : (Quotient.out q).1⁻¹ * r ∈ H' :=
    Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp ((Quotient.out_eq q).trans hmk.symm))
  ⟨h1, by simpa [mul_inv_rev] using H'.inv_mem h1⟩

/-- Every subcode `subgroupJointCode hsub e i` over `Pauli1` equals `cosetMul` of its rep. -/
theorem subgroupJointCode_eq_cosetMul {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) (i : Fin m) :
    subgroupJointCode hsub e i = cosetMul (Quotient.out (e i)).1 (H' : Set _) := by
  ext w; rw [mem_subgroupJointCode_iff, mem_cosetMul_iff]; rfl

theorem cosetMul_eq_subgroupJointCode_of_mk {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) {i : Fin m} {r : Fin n → Pauli1}
    (hr : r ∈ H) (hmk : (QuotientGroup.mk ⟨r, hr⟩ : ↥H ⧸ H'.subgroupOf H) = e i) :
    cosetMul r (H' : Set (Fin n → Pauli1)) = subgroupJointCode hsub e i := by
  obtain ⟨h1, h2⟩ := subgroupJointCode_rep_diff hr hmk
  ext w; rw [mem_cosetMul_iff, mem_subgroupJointCode_iff]
  exact ⟨fun ⟨_, hh, hw⟩ ↦ ⟨_, H'.mul_mem h1 hh, by rw [hw]; group⟩,
    fun ⟨_, hh, hw⟩ ↦ ⟨_, H'.mul_mem h2 hh, by rw [hw]; group⟩⟩

theorem subgroupJointCode_pos {n m : ℕ} {B : Type v} [Group B] {H' H : Subgroup (Fin n → B)}
    (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) : 0 < m :=
  Fin.pos_iff_nonempty.mpr ⟨e.symm (QuotientGroup.mk 1)⟩

theorem subgroupJointCode_nonempty {n m : ℕ} {B : Type v} [Group B] {H' H : Subgroup (Fin n → B)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) (i : Fin m) :
    (subgroupJointCode hsub e i).Nonempty :=
  ⟨(Quotient.out (e i)).1, 1, H'.one_mem, (mul_one _).symm⟩

theorem subgroupJointCode_disjoint {n m : ℕ} {B : Type v} [Group B] {H' H : Subgroup (Fin n → B)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) :
    Pairwise (Disjoint on subgroupJointCode hsub e) := fun i j hij ↦ by
  change Disjoint _ _; rw [Set.disjoint_left]; rintro w ⟨h₁, hh₁, hw₁⟩ ⟨h₂, hh₂, hw₂⟩
  have hc : (Quotient.out (e i)).1⁻¹ * (Quotient.out (e j)).1 = h₁ * h₂⁻¹ := by
    calc _ = (Quotient.out (e i)).1⁻¹ * ((Quotient.out (e j)).1 * h₂) * h₂⁻¹ := by group
      _ = _ := by rw [← hw₂, hw₁]; group
  have hd : (Quotient.out (e i))⁻¹ * Quotient.out (e j) ∈ H'.subgroupOf H :=
    Subgroup.mem_subgroupOf.mpr
      (by simpa [Subgroup.coe_mul, Subgroup.coe_inv, hc] using H'.mul_mem hh₁ (H'.inv_mem hh₂))
  exact hij (e.injective ((Quotient.out_eq _).symm.trans
    ((QuotientGroup.eq.mpr hd).trans (Quotient.out_eq _))))

theorem subgroupJointCode_union {n m : ℕ} {B : Type v} [Group B] {H' H : Subgroup (Fin n → B)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) :
    (subgroupJointCode hsub e).union = (H : Set (Fin n → B)) := by
  ext w; rw [JointCode.mem_union, SetLike.mem_coe]
  refine ⟨fun ⟨i, h, hh, hw⟩ ↦ hw ▸ H.mul_mem (Quotient.out (e i)).2 (hsub hh), fun hw ↦ ?_⟩
  obtain ⟨h1, _⟩ := subgroupJointCode_rep_diff hw (e.apply_symm_apply _).symm
  exact ⟨e.symm (QuotientGroup.mk ⟨w, hw⟩), _, h1, by group⟩

/-- **Rectangularity of coset joint codes**: `subgroupJointCode hsub e` is rectangular. -/
theorem isRectangularJointCode_subgroupJointCode {n m : ℕ} {B : Type v} [Group B]
    {H' H : Subgroup (Fin n → B)} (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) :
    IsRectangularJointCode (subgroupJointCode hsub e) := by
  change IsRectangular (extendedJointCode (subgroupJointCode hsub e))
  intro t a b c d hac had hbc
  by_cases htn : t.1 = n + 1
  · have hEq : joinWord t b d = joinWord t b c := funext fun s ↦ by
      have hs : s.1 < t.1 := by have := s.2; omega
      rw [joinWord_lt t b d hs, joinWord_lt t b c hs]
    rwa [hEq]
  have hnot : ¬ (Fin.last n).1 < t.1 := by simp only [Fin.val_last]; have := t.2; omega
  have htail (p₁ p₂ : PrefixWord (extendedAlphabet (fun _ ↦ B) m) t)
      (f : SuffixWord (extendedAlphabet (fun _ ↦ B) m) t) :
      tailWord (joinWord t p₁ f) = tailWord (joinWord t p₂ f) := by
    simp only [tailWord_apply, joinWord_ge t p₁ f hnot, joinWord_ge t p₂ f hnot]
  rw [mem_extendedJointCode] at hac had hbc ⊢
  obtain ⟨i₁, ⟨k₁, hk₁, hx₁⟩, ht1⟩ := hac; obtain ⟨i₂, ⟨k₂, hk₂, hx₂⟩, ht2⟩ := had
  obtain ⟨i₃, ⟨k₃, hk₃, hx₃⟩, ht3⟩ := hbc
  obtain rfl : i₃ = i₁ := ht3.symm.trans ((htail b a c).trans ht1)
  have hprod : initWord (joinWord t b d) = initWord (joinWord t a d) *
      ((initWord (joinWord t a c))⁻¹ * initWord (joinWord t b c)) := funext fun s ↦ by
    simp only [Pi.mul_apply, Pi.inv_apply, initWord_apply]
    by_cases hs : s.castSucc.1 < t.1 <;>
      [simp only [joinWord_lt t _ _ hs]; simp only [joinWord_ge t _ _ hs]] <;> group
  exact ⟨i₂, (mem_subgroupJointCode_iff hsub e).mpr ⟨k₂ * (k₁⁻¹ * k₃),
    H'.mul_mem hk₂ (H'.mul_mem (H'.inv_mem hk₁) hk₃), by rw [hprod, hx₂, hx₁, hx₃]; group⟩,
    (htail b a d).trans ht2⟩

theorem presentsJointCode_subgroupJointCode_congr {n m : ℕ} {B : Type v} [Group B]
    {H' H : Subgroup (Fin n → B)} (hsub : H' ≤ H) (e₁ e₂ : Fin m ≃ (↥H ⧸ H'.subgroupOf H))
    {T : Trellis.{u, v} n (fun _ ↦ B)} :
    T.PresentsJointCode (subgroupJointCode hsub e₁) ↔
      T.PresentsJointCode (subgroupJointCode hsub e₂) := by
  have hc (f₁ f₂ : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) (i : Fin m) :
      subgroupJointCode hsub f₂ i = subgroupJointCode hsub f₁ (f₁.symm (f₂ i)) := by
    ext w; simp only [mem_subgroupJointCode_iff, Equiv.apply_symm_apply]
  exact ⟨fun ⟨h0, g, hg⟩ ↦ ⟨h0, (e₂.trans e₁.symm).trans g, fun i ↦ by simp [hg, hc e₁ e₂ i]⟩,
    fun ⟨h0, g, hg⟩ ↦ ⟨h0, (e₁.trans e₂.symm).trans g, fun i ↦ by simp [hg, hc e₂ e₁ i]⟩⟩

/-- Quotient bijection `Fin (2 ^ (2 * k)) ≃ (↥C.N_group ⧸ C.S_group.subgroupOf C.N_group)`. -/
noncomputable def stabilizerQuotientEquiv {n k : ℕ} (C : StabilizerCode n k) :
    Fin (2 ^ (2 * k)) ≃ (↥C.N_group ⧸ C.S_group.subgroupOf C.N_group) := by
  have _ : Finite (↥C.N_group ⧸ C.S_group.subgroupOf C.N_group) :=
    Nat.finite_of_card_ne_zero (by rw [C.natCard_quotient_N_S]; positivity)
  let _ := Fintype.ofFinite (↥C.N_group ⧸ C.S_group.subgroupOf C.N_group)
  exact (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, C.natCard_quotient_N_S])).symm

/-- Canonical coset representative `ℓ_i ∈ C.N_group` of the `i`-th coset in `(N, S)`. -/
noncomputable def stabilizerRep {n k : ℕ} (C : StabilizerCode n k) (i : Fin (2 ^ (2 * k))) :
    Fin n → Pauli1 := (Quotient.out (stabilizerQuotientEquiv C i)).1

theorem stabilizerRep_mem_N_group {n k : ℕ} (C : StabilizerCode n k) (i : Fin (2 ^ (2 * k))) :
    stabilizerRep C i ∈ C.N_group := (Quotient.out (stabilizerQuotientEquiv C i)).2

/-- The `2^(2k)`-joint-code `(N, S)` of cosets of `C.S_group` in `C.N_group` (Section 5.2). -/
noncomputable def stabilizerJointCode {n k : ℕ} (C : StabilizerCode n k) :
    JointCode n (fun _ ↦ Pauli1) (2 ^ (2 * k)) :=
  subgroupJointCode C.S_group_le_N_group (stabilizerQuotientEquiv C)

theorem stabilizerJointCode_eq_cosetMul {n k : ℕ} (C : StabilizerCode n k) (i : Fin (2 ^ (2 * k))) :
    stabilizerJointCode C i = cosetMul (stabilizerRep C i) (C.S_group : Set (Fin n → Pauli1)) :=
  subgroupJointCode_eq_cosetMul C.S_group_le_N_group (stabilizerQuotientEquiv C) i

theorem stabilizerJointCode_nonempty {n k : ℕ} (C : StabilizerCode n k) (i : Fin (2 ^ (2 * k))) :
    (stabilizerJointCode C i).Nonempty :=
  subgroupJointCode_nonempty C.S_group_le_N_group (stabilizerQuotientEquiv C) i

theorem stabilizerJointCode_disjoint {n k : ℕ} (C : StabilizerCode n k) :
    Pairwise (Disjoint on stabilizerJointCode C) :=
  subgroupJointCode_disjoint C.S_group_le_N_group (stabilizerQuotientEquiv C)

theorem stabilizerJointCode_union {n k : ℕ} (C : StabilizerCode n k) :
    (stabilizerJointCode C).union = (C.N_group : Set (Fin n → Pauli1)) :=
  subgroupJointCode_union C.S_group_le_N_group (stabilizerQuotientEquiv C)

theorem isRectangularJointCode_stabilizerJointCode {n k : ℕ} (C : StabilizerCode n k) :
    IsRectangularJointCode (stabilizerJointCode C) :=
  isRectangularJointCode_subgroupJointCode C.S_group_le_N_group (stabilizerQuotientEquiv C)

/-- Minimality bundle shared across multi-goal trellis constructions. -/
theorem isMinimalJoint_bundle {n m : ℕ} {A : Fin n → Type v} [∀ t, Finite (A t)]
    {C : JointCode n A m} {T : Trellis.{u, v} n A}
    (hP : T.PresentsJointCode C) (hR : T.IsReduced) (hB : T.IsBiproper) :
    T.IsMinimalJoint C ∧
      (∀ (T' : Trellis.{u', v} n A), T'.IsMinimalJoint C → Nonempty (TrellisIso T T')) ∧
      ∀ (T' : Trellis.{u', v} n A), T'.PresentsJointCode C →
        (∀ t, Fintype.card (T.V t) ≤ Fintype.card (T'.V t)) ∧ T.numVertices ≤ T'.numVertices ∧
        (∀ t, (T.E t).card ≤ (T'.E t).card) ∧ T.numEdges ≤ T'.numEdges ∧
        (T'.IsReduced → T.edgeVertexDiff ≤ T'.edgeVertexDiff) :=
  ⟨⟨hP, fun T' hT' ↦ ((min_joint_of_isReduced_isBiproper.{u, u, v} hP hR hB).2 T' hT').2.1⟩,
    fun _ hT' ↦ isMinimalJoint_unique_of_isReduced_isBiproper hP hR hB hT',
    (min_joint_of_isReduced_isBiproper.{u, u', v} hP hR hB).2⟩

/-- By `th_joint_trellis`, `jointCanonicalTrellis (stabilizerJointCode C)` is the unique
minimal reduced biproper multi-goal trellis of `(N, S)` across all vertex universes. -/
theorem jointCanonicalTrellis_stabilizer_isMinimal {n k : ℕ} (C : StabilizerCode n k) :
    let J := jointCanonicalTrellis (stabilizerJointCode C)
    J.PresentsJointCode (stabilizerJointCode C) ∧ J.IsReduced ∧ J.IsBiproper ∧
      J.IsMinimalJoint (stabilizerJointCode C) ∧
      (∀ (T' : Trellis.{u', 0} n (fun _ ↦ Pauli1)),
        T'.IsMinimalJoint (stabilizerJointCode C) → Nonempty (TrellisIso J T')) ∧
      (∀ (T' : Trellis.{u', 0} n (fun _ ↦ Pauli1)),
        T'.PresentsJointCode (stabilizerJointCode C) →
          (∀ t, Fintype.card (J.V t) ≤ Fintype.card (T'.V t)) ∧ J.numVertices ≤ T'.numVertices ∧
          (∀ t, (J.E t).card ≤ (T'.E t).card) ∧ J.numEdges ≤ T'.numEdges ∧
          (T'.IsReduced → J.edgeVertexDiff ≤ T'.edgeVertexDiff)) :=
  th_joint_trellis (by positivity) (stabilizerJointCode_nonempty C)
    (stabilizerJointCode_disjoint C) (isRectangularJointCode_stabilizerJointCode C)

end SubgroupJointCodes

/-! ## 2. Extended Generator Matrix `G^+` (`eq:G(C+)`) and `prefixTrellis` (`sec:Shan`) -/

section ExtendedGenerator

/-- Standard unit tail vector `singleX j : Fin rL → Pauli1` (`.X` at `j`, `.I` elsewhere). -/
def singleX {rL : ℕ} (j : Fin rL) : Fin rL → Pauli1 := fun s ↦ if s = j then .X else .I

@[simp] theorem singleX_apply {rL : ℕ} (j s : Fin rL) :
    singleX j s = if s = j then .X else .I := rfl

/-- Extended generator matrix `G^+ = [G_S | I ; G_L | Q₂]` (`extension`, lines 836–842). -/
def extendPauliGenerator {rS rL n : ℕ}
    (G_S : Fin rS → Fin n → Pauli1) (G_L : Fin rL → Fin n → Pauli1) :
    Fin (rS + rL) → Fin (n + rL) → Pauli1 :=
  Fin.append (fun i ↦ Fin.append (G_S i) (1 : Fin rL → Pauli1))
    (fun j ↦ Fin.append (G_L j) (singleX j))

theorem extendPauliGenerator_def {rS rL n : ℕ}
    (G_S : Fin rS → Fin n → Pauli1) (G_L : Fin rL → Fin n → Pauli1) :
    extendPauliGenerator G_S G_L =
      Fin.append (fun i ↦ Fin.append (G_S i) (1 : Fin rL → Pauli1))
        (fun j ↦ Fin.append (G_L j) (singleX j)) := rfl

/-- Maps binary choice `b : Fin rL → Bool` to its `{I, X}^{rL}` tail vector. -/
def boolToX {rL : ℕ} (b : Fin rL → Bool) : Fin rL → Pauli1 := fun s ↦ if b s then .X else .I

lemma boolToX_injective {rL : ℕ} : Function.Injective (boolToX (rL := rL)) := fun b₁ b₂ h ↦
  funext fun s ↦ by
    have hs := congrFun h s; by_cases h1 : b₁ s <;> by_cases h2 : b₂ s <;> simp_all [boolToX]

lemma prod_ite_singleX {rL : ℕ} (b : Fin rL → Bool) :
    (∏ j : Fin rL, if b j then singleX j else 1) = boolToX b := by
  ext s; rw [Finset.prod_apply, Finset.prod_eq_single s]
  · by_cases hs : b s <;> simp [hs, singleX, boolToX, Pauli1.one_def]
  · intro j _ hj; by_cases h : b j <;> simp [h, singleX, hj.symm, Pauli1.one_def]
  · exact fun h ↦ absurd (Finset.mem_univ s) h

/-- Binary subset product `∏ j, (if b j then G_L j else 1)`. -/
def cosetWordProd {rL n : ℕ} (G_L : Fin rL → Fin n → Pauli1) (b : Fin rL → Bool) :
    Fin n → Pauli1 := ∏ j : Fin rL, if b j then G_L j else 1

theorem cosetWordProd_def {rL n : ℕ} (G_L : Fin rL → Fin n → Pauli1) (b : Fin rL → Bool) :
    cosetWordProd G_L b = ∏ j : Fin rL, if b j then G_L j else 1 := rfl

lemma cosetWordProd_mem {rL n : ℕ} {H : Subgroup (Fin n → Pauli1)}
    {G_L : Fin rL → Fin n → Pauli1} (hL : ∀ j, G_L j ∈ H) (b : Fin rL → Bool) :
    cosetWordProd G_L b ∈ H := H.prod_mem fun j _ ↦ by split_ifs; exacts [hL j, H.one_mem]

@[simp] lemma cosetWordProd_false {rL n : ℕ} (G_L : Fin rL → Fin n → Pauli1) :
    cosetWordProd G_L (fun _ ↦ false) = 1 := by simp [cosetWordProd]

lemma cosetWordProd_single {rL n : ℕ} (G_L : Fin rL → Fin n → Pauli1) (j : Fin rL) :
    cosetWordProd G_L (fun s ↦ decide (s = j)) = G_L j := by
  rw [cosetWordProd, Finset.prod_eq_single j] <;> simp +contextual

lemma cosetWordProd_mul {rL n : ℕ} (G_L : Fin rL → Fin n → Pauli1) (b₁ b₂ : Fin rL → Bool) :
    cosetWordProd G_L b₁ * cosetWordProd G_L b₂ =
      cosetWordProd G_L (fun j ↦ xor (b₁ j) (b₂ j)) := by
  simp only [cosetWordProd, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by
    by_cases h1 : b₁ j <;> by_cases h2 : b₂ j <;> simp [h1, h2]

lemma mem_closure_range_pauli_iff {r n : ℕ} (G : Fin r → Fin n → Pauli1) (w : Fin n → Pauli1) :
    w ∈ Subgroup.closure (Set.range G) ↔ ∃ b : Fin r → Bool, w = cosetWordProd G b := by
  refine ⟨fun hw ↦ ?_, fun ⟨b, hb⟩ ↦ hb ▸ Subgroup.prod_mem _ fun j _ ↦ by
    split_ifs; exacts [Subgroup.subset_closure ⟨j, rfl⟩, Subgroup.one_mem _]⟩
  induction hw using Subgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨j, rfl⟩ := hx; exact ⟨fun s ↦ decide (s = j), (cosetWordProd_single G j).symm⟩
  | one => exact ⟨fun _ ↦ false, (cosetWordProd_false G).symm⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨b₁, rfl⟩ := ha; obtain ⟨b₂, rfl⟩ := hb; exact ⟨_, cosetWordProd_mul G b₁ b₂⟩
  | inv _ _ hx => obtain ⟨b, rfl⟩ := hx; exact ⟨b, funext fun _ ↦ Pauli1.inv_eq_self _⟩

private lemma cosetWordProd_extendPauliGenerator {rS rL n : ℕ}
    (G_S : Fin rS → Fin n → Pauli1) (G_L : Fin rL → Fin n → Pauli1)
    (cS : Fin rS → Bool) (cL : Fin rL → Bool) :
    cosetWordProd (extendPauliGenerator G_S G_L) (Fin.append cS cL) =
      Fin.append (cosetWordProd G_S cS * cosetWordProd G_L cL) (boolToX cL) := by
  ext k; rw [cosetWordProd, Fin.prod_univ_add, Pi.mul_apply, Finset.prod_apply, Finset.prod_apply]
  induction k using Fin.addCases with
  | left m =>
    simp only [Fin.append_left, Pi.mul_apply, cosetWordProd, Finset.prod_apply]
    congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
    · by_cases h : cS i <;> simp [extendPauliGenerator, h]
    · by_cases h : cL i <;> simp [extendPauliGenerator, h]
  | right s =>
    simp only [Fin.append_right, ← prod_ite_singleX cL, Finset.prod_apply]
    rw [Finset.prod_eq_one fun i _ ↦ by
      by_cases h : cS i <;> simp [extendPauliGenerator, h, Pauli1.one_def], one_mul]
    exact Finset.prod_congr rfl fun j _ ↦ by by_cases h : cL j <;> simp [extendPauliGenerator, h]

/-- Exact decomposition of words generated by `extendPauliGenerator G_S G_L`. -/
theorem mem_closure_extendPauliGenerator_iff {rS rL n : ℕ}
    (G_S : Fin rS → Fin n → Pauli1) (G_L : Fin rL → Fin n → Pauli1)
    (w : Fin (n + rL) → Pauli1) :
    w ∈ Subgroup.closure (Set.range (extendPauliGenerator G_S G_L)) ↔
      ∃ s ∈ Subgroup.closure (Set.range G_S), ∃ b : Fin rL → Bool,
        w = Fin.append (s * cosetWordProd G_L b) (boolToX b) := by
  rw [mem_closure_range_pauli_iff]; constructor
  · rintro ⟨c, rfl⟩
    let cS : Fin rS → Bool := fun i ↦ c (Fin.castAdd rL i)
    let cL : Fin rL → Bool := fun j ↦ c (Fin.natAdd rS j)
    have hc : c = Fin.append cS cL := by ext k; induction k using Fin.addCases <;> simp [cS, cL]
    exact ⟨_, (mem_closure_range_pauli_iff G_S _).mpr ⟨cS, rfl⟩, cL,
      by rw [hc, cosetWordProd_extendPauliGenerator]⟩
  · rintro ⟨s, hs, b, rfl⟩; obtain ⟨cS, rfl⟩ := (mem_closure_range_pauli_iff G_S s).mp hs
    exact ⟨Fin.append cS b, (cosetWordProd_extendPauliGenerator G_S G_L cS b).symm⟩

/-- Canonical bijection between `Fin (2 ^ rL)` and `Fin rL → Bool`. -/
noncomputable def finPowTwoEquivBool (rL : ℕ) : Fin (2 ^ rL) ≃ (Fin rL → Bool) :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin rL → Bool) = 2 ^ rL)).symm

/-- Expands an extended word over `extendedAlphabet (fun _ ↦ Pauli1) (2 ^ rL)` into
`Fin (n + rL) → Pauli1`. -/
noncomputable def expandExtendedWord {n rL : ℕ}
    (c' : (t : Fin (n + 1)) → extendedAlphabet (fun _ ↦ Pauli1) (2 ^ rL) t) :
    Fin (n + rL) → Pauli1 :=
  Fin.append (initWord c') (boolToX (finPowTwoEquivBool rL (tailWord c')))

lemma cosetWordProd_mk_inj {rL n : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (G_L : Fin rL → Fin n → Pauli1) (hL_mem : ∀ j, G_L j ∈ H)
    (hL_indep : ∀ b₁ b₂ : Fin rL → Bool,
      cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ H' → b₁ = b₂) :
    Function.Injective (fun b ↦ (QuotientGroup.mk
      ⟨cosetWordProd G_L b, cosetWordProd_mem hL_mem b⟩ : ↥H ⧸ H'.subgroupOf H)) :=
  fun b₁ b₂ heq ↦ hL_indep b₁ b₂ (by
    have hm := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp heq)
    simpa [show (cosetWordProd G_L b₁)⁻¹ = cosetWordProd G_L b₁ from
      funext fun _ ↦ Pauli1.inv_eq_self _] using hm)

/-- Quotient bijection `Fin (2 ^ rL) ≃ (↥H ⧸ H'.subgroupOf H)` induced by `G_L`. -/
noncomputable def logicalGeneratorsEquiv {rL n : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (G_L : Fin rL → Fin n → Pauli1) (hL_mem : ∀ j, G_L j ∈ H)
    (hL_indep : ∀ b₁ b₂ : Fin rL → Bool,
      cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ H' → b₁ = b₂)
    (hcard : Nat.card (↥H ⧸ H'.subgroupOf H) = 2 ^ rL) : Fin (2 ^ rL) ≃ (↥H ⧸ H'.subgroupOf H) := by
  have _ : Finite (↥H ⧸ H'.subgroupOf H) := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  let _ := Fintype.ofFinite (↥H ⧸ H'.subgroupOf H)
  let f : (Fin rL → Bool) → (↥H ⧸ H'.subgroupOf H) :=
    fun b ↦ QuotientGroup.mk ⟨cosetWordProd G_L b, cosetWordProd_mem hL_mem b⟩
  exact (finPowTwoEquivBool rL).trans (Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨cosetWordProd_mk_inj G_L hL_mem hL_indep,
      by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]; simp⟩))

lemma logicalGeneratorsEquiv_apply {rL n : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (G_L : Fin rL → Fin n → Pauli1) (hL_mem : ∀ j, G_L j ∈ H)
    (hL_indep : ∀ b₁ b₂ : Fin rL → Bool,
      cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ H' → b₁ = b₂)
    (hcard : Nat.card (↥H ⧸ H'.subgroupOf H) = 2 ^ rL) (i : Fin (2 ^ rL)) :
    logicalGeneratorsEquiv G_L hL_mem hL_indep hcard i =
      QuotientGroup.mk ⟨cosetWordProd G_L (finPowTwoEquivBool rL i),
        cosetWordProd_mem hL_mem _⟩ := rfl

/-- When `H' = ⟨G_S⟩` and `H = ⟨G_S, G_L⟩` with coset-independent `G_L`, `|H / H'| = 2 ^ rL`. -/
theorem natCard_quotient_append_closure {rS rL n : ℕ}
    (G_S : Fin rS → Fin n → Pauli1) (G_L : Fin rL → Fin n → Pauli1)
    (hL_indep : ∀ b₁ b₂ : Fin rL → Bool,
      cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ Subgroup.closure (Set.range G_S) → b₁ = b₂) :
    let H' := Subgroup.closure (Set.range G_S)
    let H := Subgroup.closure (Set.range (Fin.append G_S G_L))
    Nat.card (↥H ⧸ H'.subgroupOf H) = 2 ^ rL := by
  intro H' H
  have hL_mem (j : Fin rL) : G_L j ∈ H := Subgroup.subset_closure ⟨Fin.natAdd rS j, by simp⟩
  let f : (Fin rL → Bool) → (↥H ⧸ H'.subgroupOf H) :=
    fun b ↦ QuotientGroup.mk ⟨cosetWordProd G_L b, cosetWordProd_mem hL_mem b⟩
  have hbij : Function.Bijective f := ⟨cosetWordProd_mk_inj G_L hL_mem hL_indep, fun q ↦ by
    induction q using Quotient.inductionOn' with | _ x =>
      obtain ⟨c, hc⟩ := (mem_closure_range_pauli_iff (Fin.append G_S G_L) x.1).mp x.2
      let cS : Fin rS → Bool := fun i ↦ c (Fin.castAdd rL i)
      let cL : Fin rL → Bool := fun j ↦ c (Fin.natAdd rS j)
      have hd : x.1 = cosetWordProd G_S cS * cosetWordProd G_L cL := by
        rw [hc]; dsimp only [cosetWordProd]; rw [Fin.prod_univ_add]
        congr 1 <;> exact Finset.prod_congr rfl fun k _ ↦ by simp [cS, cL]
      refine ⟨cL, QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr ?_)⟩
      change (cosetWordProd G_L cL)⁻¹ * x.1 ∈ H'
      rw [hd, show (cosetWordProd G_L cL)⁻¹ = cosetWordProd G_L cL from
        funext fun _ ↦ Pauli1.inv_eq_self _, mul_left_comm, mul_self_effective, mul_one]
      exact (mem_closure_range_pauli_iff G_S _).mpr ⟨cS, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij)]; simp

private lemma fin_append_inj {m n : ℕ} {α : Type*} {a₁ a₂ : Fin m → α} {b₁ b₂ : Fin n → α}
    (h : Fin.append a₁ b₁ = Fin.append a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨funext fun i ↦ by simpa using congrFun h (Fin.castAdd n i),
   funext fun j ↦ by simpa using congrFun h (Fin.natAdd m j)⟩

/-- **Lemma (`eq:G(C+)`, lines 833–852)**: under tail compression `expandExtendedWord`, the
group code generated by `extendPauliGenerator G_S G_L` identifies with
`extendedJointCode (subgroupJointCode hsub eL)`, and both are rectangular. -/
theorem extendPauliGenerator_eq_extendedJointCode {rS rL n : ℕ}
    {H' H : Subgroup (Fin n → Pauli1)} (hsub : H' ≤ H)
    (G_S : Fin rS → Fin n → Pauli1) (G_L : Fin rL → Fin n → Pauli1)
    (hS : Subgroup.closure (Set.range G_S) = H') (hL_mem : ∀ j, G_L j ∈ H)
    (hL_indep : ∀ b₁ b₂ : Fin rL → Bool,
      cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ H' → b₁ = b₂)
    (hcard : Nat.card (↥H ⧸ H'.subgroupOf H) = 2 ^ rL) :
    let eL := logicalGeneratorsEquiv G_L hL_mem hL_indep hcard
    let C := subgroupJointCode hsub eL
    (∀ c' : (t : Fin (n + 1)) → extendedAlphabet (fun _ ↦ Pauli1) (2 ^ rL) t,
      expandExtendedWord c' ∈ Subgroup.closure (Set.range (extendPauliGenerator G_S G_L)) ↔
        c' ∈ extendedJointCode C) ∧
      (∀ w ∈ Subgroup.closure (Set.range (extendPauliGenerator G_S G_L)),
        ∃ c' ∈ extendedJointCode C, w = expandExtendedWord c') ∧
      IsRectangularJointCode C ∧
      IsRectangular (Subgroup.closure (Set.range (extendPauliGenerator G_S G_L)) :
        Set (Fin (n + rL) → Pauli1)) := by
  intro eL C
  have hiff c' : expandExtendedWord c' ∈ Subgroup.closure
      (Set.range (extendPauliGenerator G_S G_L)) ↔ c' ∈ extendedJointCode C := by
    rw [mem_closure_extendPauliGenerator_iff, mem_extendedJointCode, hS]; constructor
    · rintro ⟨s, hs, b, heq⟩; obtain ⟨h1, h2⟩ := fin_append_inj heq
      have hmk : (QuotientGroup.mk ⟨cosetWordProd G_L b, cosetWordProd_mem hL_mem b⟩ :
          ↥H ⧸ H'.subgroupOf H) = eL (tailWord c') :=
        (boolToX_injective h2) ▸ (logicalGeneratorsEquiv_apply G_L _ _ _ _).symm
      refine ⟨tailWord c', ?_, rfl⟩; dsimp only [C]
      rw [← cosetMul_eq_subgroupJointCode_of_mk hsub eL _ hmk, mem_cosetMul_iff]
      exact ⟨s, hs, by rw [h1, mul_comm]⟩
    · rintro ⟨i, hi, htail⟩
      have hcos := cosetMul_eq_subgroupJointCode_of_mk hsub eL _
        (logicalGeneratorsEquiv_apply G_L hL_mem hL_indep hcard i).symm
      dsimp only [C] at hi; rw [← hcos, mem_cosetMul_iff] at hi; obtain ⟨s, hs, hs_eq⟩ := hi
      exact ⟨s, hs, finPowTwoEquivBool rL i, by rw [expandExtendedWord, htail, hs_eq, mul_comm]⟩
  refine ⟨hiff, fun w hw ↦ ?_, isRectangularJointCode_subgroupJointCode hsub eL,
    isRectangular_subgroup _⟩
  obtain ⟨s, hs, b, rfl⟩ := (mem_closure_extendPauliGenerator_iff G_S G_L w).mp hw
  let c' := appendTail (s * cosetWordProd G_L b) ((finPowTwoEquivBool rL).symm b)
  have hcw : expandExtendedWord c' = Fin.append (s * cosetWordProd G_L b) (boolToX b) := by
    simp [expandExtendedWord, c']
  exact ⟨c', (hiff c').mp (hcw ▸ hw), hcw.symm⟩

/-- **Dimension clause of Lemma (`eq:G(C+)`, lines 833–846)**: the extended group code generated by
`extendPauliGenerator G_S G_L` has the same `ZMod 2`-dimension as `H`. -/
theorem extendPauliGenerator_finrank {rS rL n : ℕ}
    {H' H : Subgroup (Fin n → Pauli1)} (hsub : H' ≤ H)
    (G_S : Fin rS → Fin n → Pauli1) (G_L : Fin rL → Fin n → Pauli1)
    (hS : Subgroup.closure (Set.range G_S) = H') (hL_mem : ∀ j, G_L j ∈ H)
    (hL_indep : ∀ b₁ b₂ : Fin rL → Bool,
      cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ H' → b₁ = b₂)
    (hcard : Nat.card (↥H ⧸ H'.subgroupOf H) = 2 ^ rL) :
    Module.finrank (ZMod 2)
        (phaseSubmodule (Subgroup.closure (Set.range (extendPauliGenerator G_S G_L)))) =
      Module.finrank (ZMod 2) (phaseSubmodule H) := by
  let G := Subgroup.closure (Set.range (extendPauliGenerator G_S G_L))
  let eL := logicalGeneratorsEquiv G_L hL_mem hL_indep hcard
  let C := subgroupJointCode hsub eL
  have hspec := extendPauliGenerator_eq_extendedJointCode hsub G_S G_L hS hL_mem hL_indep hcard
  have hbij : Function.Bijective
      (fun w : ↥G ↦ (⟨fun i : Fin n ↦ w.1 (Fin.castAdd rL i), by
        obtain ⟨s, hs, b, hw⟩ := (mem_closure_extendPauliGenerator_iff G_S G_L w.1).mp w.2
        have h1 : (fun i : Fin n ↦ w.1 (Fin.castAdd rL i)) = s * cosetWordProd G_L b := by
          ext i; rw [hw]; simp
        rw [h1, hS] at *
        exact H.mul_mem (hsub hs) (cosetWordProd_mem hL_mem b)⟩ : ↥H)) := by
    refine ⟨fun w₁ w₂ h ↦ Subtype.ext ?_, fun y ↦ ?_⟩
    · obtain ⟨s₁, hs₁, b₁, hw₁⟩ := (mem_closure_extendPauliGenerator_iff G_S G_L w₁.1).mp w₁.2
      obtain ⟨s₂, hs₂, b₂, hw₂⟩ := (mem_closure_extendPauliGenerator_iff G_S G_L w₂.1).mp w₂.2
      have hhead : s₁ * cosetWordProd G_L b₁ = s₂ * cosetWordProd G_L b₂ := by
        ext i
        have hi := congrFun (congrArg Subtype.val h) i
        dsimp only at hi
        rwa [hw₁, hw₂, Fin.append_left, Fin.append_left] at hi
      have hdiff : cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ H' := by
        rw [← hS]
        have hmul : cosetWordProd G_L b₁ * cosetWordProd G_L b₂ = s₁ * s₂ := by
          have := congrArg (s₁ * ·) hhead
          calc cosetWordProd G_L b₁ * cosetWordProd G_L b₂
              = (s₁ * s₁) * cosetWordProd G_L b₁ * cosetWordProd G_L b₂ := by simp
            _ = s₁ * (s₁ * cosetWordProd G_L b₁) * cosetWordProd G_L b₂ := by ac_rfl
            _ = s₁ * (s₂ * cosetWordProd G_L b₂) * cosetWordProd G_L b₂ := by rw [hhead]
            _ = (s₁ * s₂) * (cosetWordProd G_L b₂ * cosetWordProd G_L b₂) := by ac_rfl
            _ = s₁ * s₂ := by simp
        rw [hmul]; exact Subgroup.mul_mem _ hs₁ hs₂
      have hb : b₁ = b₂ := hL_indep b₁ b₂ hdiff
      rw [hw₁, hw₂, hhead, hb]
    · have hy : y.1 ∈ C.union := (subgroupJointCode_union hsub eL).symm ▸ y.2
      obtain ⟨i, hi⟩ := (JointCode.mem_union C).mp hy
      let c' := appendTail y.1 i
      have hc' : c' ∈ extendedJointCode C := (appendTail_mem_extendedJointCode).mpr hi
      have hmem : expandExtendedWord c' ∈ G := (hspec.1 c').mpr hc'
      refine ⟨⟨expandExtendedWord c', hmem⟩, Subtype.ext ?_⟩
      ext j; simp [expandExtendedWord, c']
  have hcard_eq : Nat.card ↥G = Nat.card ↥H := Nat.card_eq_of_bijective _ hbij
  rw [natCard_subgroup_eq_pow_finrank G, natCard_subgroup_eq_pow_finrank H] at hcard_eq
  exact Nat.pow_right_injective (by decide : 1 < 2) hcard_eq

/-- For an `[[n, k]]` stabilizer code, the extended joint code generated by
`extendPauliGenerator G_S G_L` has length `n + 2k` and `ZMod 2`-dimension `n + k`
(Lemma `eq:G(C+)`, `samplepaper.tex:845`). -/
theorem extendPauliGenerator_stabilizer_finrank {n k rS : ℕ} (C : StabilizerCode n k)
    (G_S : Fin rS → Fin n → Pauli1) (G_L : Fin (2 * k) → Fin n → Pauli1)
    (hS : Subgroup.closure (Set.range G_S) = C.S_group)
    (hL_mem : ∀ j, G_L j ∈ C.N_group)
    (hL_indep : ∀ b₁ b₂ : Fin (2 * k) → Bool,
      cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ C.S_group → b₁ = b₂) :
    Module.finrank (ZMod 2)
        (phaseSubmodule (Subgroup.closure (Set.range (extendPauliGenerator G_S G_L)))) =
      n + k := by
  rw [extendPauliGenerator_finrank C.S_group_le_N_group G_S G_L hS hL_mem hL_indep
    C.natCard_quotient_N_S]
  have hN := natCard_subgroup_eq_pow_finrank C.N_group
  rw [C.natCard_N_group] at hN
  exact Nat.pow_right_injective (by decide : 1 < 2) hN.symm

/-- Truncation of a length-`(n + r)` trellis to its initial `n` sections. -/
def prefixTrellis {n r : ℕ} {A : Fin (n + r) → Type v} (T : Trellis.{u, v} (n + r) A) :
    Trellis.{u, v} n (fun t ↦ A (Fin.castAdd r t)) where
  V t := T.V ⟨t.1, by omega⟩; fintypeV t := T.fintypeV ⟨t.1, by omega⟩
  decEqV t := T.decEqV ⟨t.1, by omega⟩; E t := T.E (Fin.castAdd r t)

lemma prefixTrellis_isReduced {n r : ℕ} {A : Fin (n + r) → Type v} {T : Trellis.{u, v} (n + r) A}
    (hR : T.IsReduced) : (prefixTrellis T).IsReduced := fun t v ↦
  let ⟨p, hp⟩ := hR ⟨t.1, by omega⟩ v
  ⟨⟨fun s ↦ p.verts ⟨s.1, by omega⟩, fun s ↦ p.word (Fin.castAdd r s),
    fun s ↦ p.edge_mem (Fin.castAdd r s)⟩, hp⟩

lemma prefixTrellis_isBiproper {n r : ℕ} {A : Fin (n + r) → Type v} {T : Trellis.{u, v} (n + r) A}
    (hB : T.IsBiproper) : (prefixTrellis T).IsBiproper :=
  ⟨fun t ↦ hB.1 (Fin.castAdd r t), fun t ↦ hB.2 (Fin.castAdd r t)⟩

end ExtendedGenerator

end Papers.arxiv_2410_07897
end
