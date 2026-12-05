module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary, K. V. Krishna,
   "Word-Representability of Graphs with respect to Split Recomposition", arXiv:2401.01954 (v1),
   https://arxiv.org/abs/2401.01954. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01954.ComparabilityPrimeDeletion

/-!
# Gallai's Unique Transitive Orientation Theorem for Prime Comparability Graphs

This module proves Gallai's uniqueness theorem for prime comparability graphs: if a finite simple
graph $G$ on at least $3$ vertices has no nontrivial proper autonomous set (module), then any two
partial orders whose comparability graph is $G$ are either identical or dual to one another.

## Main declarations

- `Papers.arxiv_2401_01954.exists_prime_delete_one_or_two`: existence of a prime one- or
  two-vertex deletion in any finite prime simple graph on at least $6$ vertices.
- `Papers.arxiv_2401_01954.partialOrder_eq_or_eq_dual_of_no_proper_module`: if $|V| \ge 3$ and
  $G = \mathrm{comp}(P_1) = \mathrm{comp}(P_2)$ has no nontrivial proper module,
  then $P_2 = P_1$ or $P_2 = P_1^{\mathrm{op}}$.

## Source correspondence

- Supporting order-theoretic ingredient for Section 2 (`paper.tex`,
  line 94) and Section 4.2 (`paper.tex`, line 341): $\mathcal{R}^p(G) = k \iff \dim(P_G) = k$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01954

open SimpleGraph

section GallaiOrientation

/-- **Schmerl–Trotter prime vertex-deletion lemma**: every finite prime simple graph on at
least `6` vertices contains either a single vertex or a pair of distinct vertices whose deletion
leaves a prime induced subgraph. -/
theorem exists_prime_delete_one_or_two {W : Type*} [Fintype W] (GW : SimpleGraph W)
    (hkW : 6 ≤ Fintype.card W)
    (hprimeW : ∀ M : Set W, IsModule GW M → Nontrivial {x : W // x ∈ M} → M = Set.univ) :
    (∃ v : W, ∀ M : Set {x : W // x ≠ v}, IsModule (GW.induce {x : W | x ≠ v}) M →
      Nontrivial {y : {x : W // x ≠ v} // y ∈ M} → M = Set.univ) ∨
    (∃ u v : W, u ≠ v ∧ ∀ M : Set {x : W // x ≠ u ∧ x ≠ v},
      IsModule (GW.induce {x : W | x ≠ u ∧ x ≠ v}) M →
      Nontrivial {y : {x : W // x ≠ u ∧ x ≠ v} // y ∈ M} → M = Set.univ) := by
  classical
  have hcard_congr : ∀ {S₁ S₂ : Set W} {inst1 : DecidablePred (· ∈ S₁)}
      {inst2 : DecidablePred (· ∈ S₂)},
      S₁ = S₂ →
      @Finset.card W (@Finset.filter W (· ∈ S₁) inst1 Finset.univ) =
      @Finset.card W (@Finset.filter W (· ∈ S₂) inst2 Finset.univ) := by
    intro S₁ S₂ inst1 inst2 h; subst h; congr 1; ext x; simp
  have hnot_mod_W : ∀ S : Set W,
      2 ≤ (Finset.univ.filter (· ∈ S)).card →
      (Finset.univ.filter (· ∈ S)).card ≤ Fintype.card W - 2 →
      IsModule GW S → False := by
    intro S hS2 hSle hSmod
    have h1 : 1 < (Finset.univ.filter (· ∈ S)).card := by omega
    rw [Finset.one_lt_card] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have huniv := hprimeW S hSmod ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (Subtype.mk.inj h)⟩⟩
    have hcard : (Finset.univ.filter (· ∈ S)).card = Fintype.card W := by simp [huniv]
    omega
  have hnot_mod_W1 : ∀ S : Set W,
      2 ≤ (Finset.univ.filter (· ∈ S)).card →
      (Finset.univ.filter (· ∈ S)).card ≤ Fintype.card W - 1 →
      IsModule GW S → False := by
    intro S hS2 hSle hSmod
    by_cases hSle2 : (Finset.univ.filter (· ∈ S)).card ≤ Fintype.card W - 2
    · exact hnot_mod_W S hS2 hSle2 hSmod
    · have h1 : 1 < (Finset.univ.filter (· ∈ S)).card := by omega
      rw [Finset.one_lt_card] at h1
      obtain ⟨a, ha, b, hb, hab⟩ := h1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have huniv := hprimeW S hSmod ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (Subtype.mk.inj h)⟩⟩
      have hcard : (Finset.univ.filter (· ∈ S)).card = Fintype.card W := by simp [huniv]
      omega
  have hncard_W : ∀ S : Set W, S.ncard = (Finset.univ.filter (· ∈ S)).card := fun S ↦ by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp
  have hex_P4 : ∃ v₁ v₂ v₃ v₄ : W,
      GW.Adj v₁ v₂ ∧ GW.Adj v₂ v₃ ∧ GW.Adj v₃ v₄ ∧
      ¬ GW.Adj v₁ v₃ ∧ ¬ GW.Adj v₁ v₄ ∧ ¬ GW.Adj v₂ v₄ := by
    by_contra hnoP4
    push Not at hnoP4
    obtain ⟨S, hSmod, hS2, hSle⟩ := exists_module_of_not_induced_P4 GW (by omega)
      (fun v₁ v₂ v₃ v₄ h12 h23 h34 h13 h14 h24 ↦ h24 (hnoP4 v₁ v₂ v₃ v₄ h12 h23 h34 h13 h14))
    exact hnot_mod_W1 S (by rw [← hncard_W]; exact hS2) (by rw [← hncard_W]; exact hSle) hSmod
  obtain ⟨v₁, v₂, v₃, v₄, h12, h23, h34, h13, h14, h24⟩ := hex_P4
  have h12_ne : v₁ ≠ v₂ := GW.ne_of_adj h12
  have h23_ne : v₂ ≠ v₃ := GW.ne_of_adj h23
  have h34_ne : v₃ ≠ v₄ := GW.ne_of_adj h34
  have h13_ne : v₁ ≠ v₃ := fun h ↦ h14 (h ▸ h34)
  have h14_ne : v₁ ≠ v₄ := fun h ↦ h24 (h ▸ h12).symm
  have h24_ne : v₂ ≠ v₄ := fun h ↦ h14 (h ▸ h12)
  have hB4_card : (Finset.univ.filter (· ∈ ({v₁, v₂, v₃, v₄} : Set W))).card = 4 := by
    have heq : Finset.univ.filter (· ∈ ({v₁, v₂, v₃, v₄} : Set W)) = {v₁, v₂, v₃, v₄} := by
      ext x; simp
    rw [heq, Finset.card_insert_of_notMem (by simp [h12_ne, h13_ne, h14_ne]),
      Finset.card_insert_of_notMem (by simp [h23_ne, h24_ne]),
      Finset.card_pair h34_ne]
  have hB4_prime : IsPrimeSet GW {v₁, v₂, v₃, v₄} := isPrimeSet_P4 h12 h23 h34 h13 h14 h24
  have hex_top : ∀ d : ℕ, ∀ U : Set W,
      IsPrimeSet GW U →
      4 ≤ (Finset.univ.filter (· ∈ U)).card →
      (Finset.univ.filter (· ∈ U)).card ≤ Fintype.card W - 1 →
      Fintype.card W - 1 - (Finset.univ.filter (· ∈ U)).card ≤ d →
      ∃ U' : Set W, IsPrimeSet GW U' ∧
        ((Finset.univ.filter (· ∈ U')).card = Fintype.card W - 1 ∨
         (Finset.univ.filter (· ∈ U')).card = Fintype.card W - 2) := by
    intro d
    induction d with
    | zero =>
      intro U hUprime hU4 hUle hd
      exact ⟨U, hUprime, Or.inl (by omega)⟩
    | succ d ih =>
      intro U hUprime hU4 hUle hd
      by_cases hdone : (Finset.univ.filter (· ∈ U)).card = Fintype.card W - 1 ∨
          (Finset.univ.filter (· ∈ U)).card = Fintype.card W - 2
      · exact ⟨U, hUprime, hdone⟩
      · obtain ⟨U', hU'card, hU'prime⟩ := exists_prime_extension GW
          (fun S h2 hle hmod ↦ hnot_mod_W S (by rw [← hncard_W]; exact h2)
            (by rw [← hncard_W]; exact hle) hmod)
          U (by rw [hncard_W]; exact hU4) (by rw [hncard_W]; omega) hUprime
        have hU'card_fin :
            (Finset.univ.filter (· ∈ U')).card = (Finset.univ.filter (· ∈ U)).card + 1 ∨
            (Finset.univ.filter (· ∈ U')).card = (Finset.univ.filter (· ∈ U)).card + 2 := by
          rw [← hncard_W U', ← hncard_W U]; exact hU'card
        exact ih U' hU'prime (by omega) (by omega) (by omega)
  have hB4_card' : ∀ {inst : DecidablePred (· ∈ ({v₁, v₂, v₃, v₄} : Set W))},
      @Finset.card W (@Finset.filter W (· ∈ ({v₁, v₂, v₃, v₄} : Set W)) inst Finset.univ) = 4 :=
    (hcard_congr rfl).trans hB4_card
  obtain ⟨U, hUprime, hUcard⟩ := hex_top (Fintype.card W - 5) {v₁, v₂, v₃, v₄} hB4_prime
    hB4_card'.ge (by rw [hB4_card']; omega) (by rw [hB4_card']; omega)
  rcases hUcard with hcard1 | hcard2
  · left
    have hdiff_card : (Finset.univ \ Finset.univ.filter (· ∈ U)).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ]
      omega
    rw [Finset.card_eq_one] at hdiff_card
    obtain ⟨v, hv_eq⟩ := hdiff_card
    have hv_mem : v ∈ Finset.univ \ Finset.univ.filter (· ∈ U) := by
      rw [hv_eq]; exact Finset.mem_singleton_self v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter] at hv_mem
    have hU_eq : U = {x : W | x ≠ v} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hxU hxv; exact hv_mem (hxv ▸ hxU)
      · intro hxv
        by_contra hxU
        have hmem : x ∈ Finset.univ \ Finset.univ.filter (· ∈ U) := by simp [hxU]
        rw [hv_eq, Finset.mem_singleton] at hmem
        exact hxv hmem
    rw [hU_eq] at hUprime
    exact ⟨v, hUprime⟩
  · right
    have hdiff_card : (Finset.univ \ Finset.univ.filter (· ∈ U)).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ]
      omega
    rw [Finset.card_eq_two] at hdiff_card
    obtain ⟨u, v, huv, huv_eq⟩ := hdiff_card
    have hu_mem : u ∈ Finset.univ \ Finset.univ.filter (· ∈ U) := by rw [huv_eq]; simp
    have hv_mem : v ∈ Finset.univ \ Finset.univ.filter (· ∈ U) := by rw [huv_eq]; simp
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter] at hu_mem hv_mem
    have hU_eq : U = {x : W | x ≠ u ∧ x ≠ v} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hxU; exact ⟨fun hxu ↦ hu_mem (hxu ▸ hxU), fun hxv ↦ hv_mem (hxv ▸ hxU)⟩
      · rintro ⟨hxu, hxv⟩
        by_contra hxU
        have hmem : x ∈ Finset.univ \ Finset.univ.filter (· ∈ U) := by simp [hxU]
        rw [huv_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact hxu rfl
        · exact hxv rfl
    rw [hU_eq] at hUprime
    exact ⟨u, v, huv, hUprime⟩

/-- Gallai's uniqueness theorem for prime comparability graphs: if `G` on `|V| ≥ 3` vertices has
no nontrivial proper module, then any two partial orders with comparability graph `G` are equal
or dual to one another. -/
theorem partialOrder_eq_or_eq_dual_of_no_proper_module.{u} {V : Type u}
    (P₁ P₂ : PartialOrder V) [Fintype V] (hcard : 3 ≤ Fintype.card V)
    (hcomp : @Order.comparabilityGraph V P₁ = @Order.comparabilityGraph V P₂)
    (hprime : ∀ M : Set V, IsModule (@Order.comparabilityGraph V P₁) M →
      Nontrivial {x : V // x ∈ M} → M = Set.univ) :
    (∀ u v : V, @LE.le V P₂.toLE u v ↔ @LE.le V P₁.toLE u v) ∨
    (∀ u v : V, @LE.le V P₂.toLE u v ↔ @LE.le V P₁.toLE v u) := by
  classical
  suffices hmain : ∀ (n : ℕ), 3 ≤ n →
      ∀ {W : Type u} (Q₁ Q₂ : PartialOrder W) [Fintype W],
        Fintype.card W = n →
        @Order.comparabilityGraph W Q₁ = @Order.comparabilityGraph W Q₂ →
        (∀ M : Set W, IsModule (@Order.comparabilityGraph W Q₁) M →
          Nontrivial {x : W // x ∈ M} → M = Set.univ) →
        (∀ u v : W, @LE.le W Q₂.toLE u v ↔ @LE.le W Q₁.toLE u v) ∨
        (∀ u v : W, @LE.le W Q₂.toLE u v ↔ @LE.le W Q₁.toLE v u) from
    hmain (Fintype.card V) hcard (W := V) P₁ P₂ rfl hcomp hprime
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn3 W Q₁ Q₂ _ hkW hcompW hprimeW
    classical
    let GW := @Order.comparabilityGraph W Q₁
    let lt1 : W → W → Prop := @LT.lt W Q₁.toLT
    let lt2 : W → W → Prop := @LT.lt W Q₂.toLT
    have lt1_trans : ∀ {a b c : W}, lt1 a b → lt1 b c → lt1 a c := @lt_trans W Q₁.toPreorder
    have lt2_trans : ∀ {a b c : W}, lt2 a b → lt2 b c → lt2 a c := @lt_trans W Q₂.toPreorder
    have lt1_irrefl : ∀ a : W, ¬ lt1 a a := @lt_irrefl W Q₁.toPreorder
    have lt2_irrefl : ∀ a : W, ¬ lt2 a a := @lt_irrefl W Q₂.toPreorder
    have le1_of_lt : ∀ {a b : W}, lt1 a b → @LE.le W Q₁.toLE a b := @le_of_lt W Q₁.toPreorder
    have le2_of_lt : ∀ {a b : W}, lt2 a b → @LE.le W Q₂.toLE a b := @le_of_lt W Q₂.toPreorder
    have lt1_of_le_ne : ∀ {a b : W}, @LE.le W Q₁.toLE a b → a ≠ b → lt1 a b :=
      @lt_of_le_of_ne W Q₁
    have lt2_of_le_ne : ∀ {a b : W}, @LE.le W Q₂.toLE a b → a ≠ b → lt2 a b :=
      @lt_of_le_of_ne W Q₂
    have hG_iff1 : ∀ a b : W, GW.Adj a b ↔ lt1 a b ∨ lt1 b a := fun _ _ ↦ Iff.rfl
    have hG_iff2 : ∀ a b : W, GW.Adj a b ↔ lt2 a b ∨ lt2 b a := by
      intro a b
      exact (congrFun (congrFun (congrArg SimpleGraph.Adj hcompW) a) b).to_iff
    have hlt_iff : ∀ a b : W, (lt1 a b ∨ lt1 b a) ↔ (lt2 a b ∨ lt2 b a) :=
      fun a b ↦ (hG_iff1 a b).symm.trans (hG_iff2 a b)
    by_cases hsame : ∀ u v : W, @LE.le W Q₂.toLE u v ↔ @LE.le W Q₁.toLE u v
    · exact Or.inl hsame
    by_cases hdual : ∀ u v : W, @LE.le W Q₂.toLE u v ↔ @LE.le W Q₁.toLE v u
    · exact Or.inr hdual
    exfalso
    let H : SimpleGraph W :=
      { Adj := fun a b ↦ GW.Adj a b ∧ ((lt1 a b ∧ lt2 a b) ∨ (lt1 b a ∧ lt2 b a)),
        symm := ⟨fun _ _ ⟨hadj, hor⟩ ↦ ⟨hadj.symm, hor.symm⟩⟩,
        loopless := ⟨fun a ⟨hadj, _⟩ ↦ GW.loopless.irrefl a hadj⟩ }
    let H' : SimpleGraph W :=
      { Adj := fun a b ↦ GW.Adj a b ∧ ((lt1 a b ∧ lt2 b a) ∨ (lt1 b a ∧ lt2 a b)),
        symm := ⟨fun _ _ ⟨hadj, hor⟩ ↦ ⟨hadj.symm, hor.symm⟩⟩,
        loopless := ⟨fun a ⟨hadj, _⟩ ↦ GW.loopless.irrefl a hadj⟩ }
    have hG_to_H_or_H' : ∀ a b : W, GW.Adj a b → H.Adj a b ∨ H'.Adj a b := by
      intro a b hab
      rcases (hG_iff1 a b).mp hab with h1 | h1 <;> rcases (hG_iff2 a b).mp hab with h2 | h2
      · exact Or.inl ⟨hab, Or.inl ⟨h1, h2⟩⟩
      · exact Or.inr ⟨hab, Or.inl ⟨h1, h2⟩⟩
      · exact Or.inr ⟨hab, Or.inr ⟨h1, h2⟩⟩
      · exact Or.inl ⟨hab, Or.inr ⟨h1, h2⟩⟩
    have hexH : ∃ u₀ v₀ : W, H.Adj u₀ v₀ := by
      by_contra hno
      push Not at hno
      apply hdual
      intro u v
      by_cases huv_eq : u = v
      · subst huv_eq; exact ⟨fun _ ↦ Q₁.le_refl u, fun _ ↦ Q₂.le_refl u⟩
      constructor
      · intro huv2
        have hlt2 := lt2_of_le_ne huv2 huv_eq
        have hadj := (hG_iff2 u v).mpr (Or.inl hlt2)
        rcases (hG_to_H_or_H' u v hadj).resolve_left (hno u v) with ⟨_, ⟨_, h2⟩ | ⟨h1, _⟩⟩
        · exact absurd (lt2_trans hlt2 h2) (lt2_irrefl u)
        · exact le1_of_lt h1
      · intro hvu1
        have hlt1 := lt1_of_le_ne hvu1 (Ne.symm huv_eq)
        have hadj := (hG_iff1 u v).mpr (Or.inr hlt1)
        rcases (hG_to_H_or_H' u v hadj).resolve_left (hno u v) with ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · exact absurd (lt1_trans hlt1 h1) (lt1_irrefl v)
        · exact le2_of_lt h2
    have hexH' : ∃ u₁ v₁ : W, H'.Adj u₁ v₁ := by
      by_contra hno
      push Not at hno
      apply hsame
      intro u v
      by_cases huv_eq : u = v
      · subst huv_eq; exact ⟨fun _ ↦ Q₁.le_refl u, fun _ ↦ Q₂.le_refl u⟩
      constructor
      · intro huv2
        have hlt2 := lt2_of_le_ne huv2 huv_eq
        have hadj := (hG_iff2 u v).mpr (Or.inl hlt2)
        rcases (hG_to_H_or_H' u v hadj).resolve_right (hno u v) with ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · exact le1_of_lt h1
        · exact absurd (lt2_trans hlt2 h2) (lt2_irrefl u)
      · intro huv1
        have hlt1 := lt1_of_le_ne huv1 huv_eq
        have hadj := (hG_iff1 u v).mpr (Or.inl hlt1)
        rcases (hG_to_H_or_H' u v hadj).resolve_right (hno u v) with ⟨_, ⟨_, h2⟩ | ⟨h1, _⟩⟩
        · exact le2_of_lt h2
        · exact absurd (lt1_trans hlt1 h1) (lt1_irrefl u)
    have hsep : ∀ a b c : W, H.Adj a b → H'.Adj a c → GW.Adj b c := by
      intro a b c ⟨_, hH⟩ ⟨_, hH'⟩
      rcases hH with ⟨hab1, hab2⟩ | ⟨hba1, hba2⟩ <;>
      rcases hH' with ⟨hac1, hca2⟩ | ⟨hca1, hac2⟩
      · exact (hG_iff2 b c).mpr (Or.inr (lt2_trans hca2 hab2))
      · exact (hG_iff1 b c).mpr (Or.inr (lt1_trans hca1 hab1))
      · exact (hG_iff1 b c).mpr (Or.inl (lt1_trans hba1 hac1))
      · exact (hG_iff2 b c).mpr (Or.inl (lt2_trans hba2 hac2))
    have hH_conn : ∀ u v : W, H.Reachable u v := by
      obtain ⟨u₀, v₀, huv₀⟩ := hexH
      have huniv : {w : W | H.Reachable u₀ w} = Set.univ := by
        refine hprimeW _ ?_ ⟨⟨⟨u₀, Reachable.refl _⟩, ⟨v₀, huv₀.reachable⟩,
          fun h ↦ H.loopless.irrefl u₀ (Subtype.mk.inj h ▸ huv₀)⟩⟩
        intro z hz
        by_cases hex_adj : ∃ w ∈ {w : W | H.Reachable u₀ w}, GW.Adj z w
        · left
          obtain ⟨w, hw, hzw⟩ := hex_adj
          have hzH' : H'.Adj z w :=
            (hG_to_H_or_H' z w hzw).resolve_left (fun hH ↦ hz (hw.trans hH.symm.reachable))
          intro w' hw'
          rcases hw.symm.trans hw' with ⟨p⟩
          have hstep : ∀ {a b : W} (q : H.Walk a b),
              a ∈ {w : W | H.Reachable u₀ w} → H'.Adj z a → H'.Adj z b := by
            intro a b q
            induction q with
            | nil => exact fun _ h ↦ h
            | @cons a b c hab q' ih =>
              intro ha hza
              have hzb : GW.Adj z b := (hsep a b z hab hza.symm).symm
              have hzH'b : H'.Adj z b := (hG_to_H_or_H' z b hzb).resolve_left
                (fun hH ↦ hz (ha.trans (hab.reachable.trans hH.symm.reachable)))
              exact ih (ha.trans hab.reachable) hzH'b
          exact (hstep p hw hzH').1
        · right; push Not at hex_adj; exact hex_adj
      intro u v
      exact (huniv ▸ Set.mem_univ u : u ∈ {w | H.Reachable u₀ w}).symm.trans
        (huniv ▸ Set.mem_univ v : v ∈ {w | H.Reachable u₀ w})
    have hH'_conn : ∀ u v : W, H'.Reachable u v := by
      obtain ⟨u₁, v₁, huv₁⟩ := hexH'
      have huniv : {w : W | H'.Reachable u₁ w} = Set.univ := by
        refine hprimeW _ ?_ ⟨⟨⟨u₁, Reachable.refl _⟩, ⟨v₁, huv₁.reachable⟩,
          fun h ↦ H'.loopless.irrefl u₁ (Subtype.mk.inj h ▸ huv₁)⟩⟩
        intro z hz
        by_cases hex_adj : ∃ w ∈ {w : W | H'.Reachable u₁ w}, GW.Adj z w
        · left
          obtain ⟨w, hw, hzw⟩ := hex_adj
          have hzH : H.Adj z w :=
            (hG_to_H_or_H' z w hzw).resolve_right (fun hH' ↦ hz (hw.trans hH'.symm.reachable))
          intro w' hw'
          rcases hw.symm.trans hw' with ⟨p⟩
          have hstep : ∀ {a b : W} (q : H'.Walk a b),
              a ∈ {w : W | H'.Reachable u₁ w} → H.Adj z a → H.Adj z b := by
            intro a b q
            induction q with
            | nil => exact fun _ h ↦ h
            | @cons a b c hab q' ih =>
              intro ha hza
              have hzb : GW.Adj z b := hsep a z b hza.symm hab
              have hzHb : H.Adj z b := (hG_to_H_or_H' z b hzb).resolve_right
                (fun hH' ↦ hz (ha.trans (hab.reachable.trans hH'.symm.reachable)))
              exact ih (ha.trans hab.reachable) hzHb
          exact (hstep p hw hzH).1
        · right; push Not at hex_adj; exact hex_adj
      intro u v
      exact (huniv ▸ Set.mem_univ u : u ∈ {w | H'.Reachable u₁ w}).symm.trans
        (huniv ▸ Set.mem_univ v : v ∈ {w | H'.Reachable u₁ w})
    by_cases hn6 : 6 ≤ n
    · rcases exists_prime_delete_one_or_two GW (hkW.symm ▸ hn6) hprimeW with
        ⟨v, hv_prime⟩ | ⟨u, v, huv, huv_prime⟩
      · let Q := {x : W // x ≠ v}
        let PQ₁ : PartialOrder Q := @Subtype.partialOrder W Q₁ (· ≠ v)
        let PQ₂ : PartialOrder Q := @Subtype.partialOrder W Q₂ (· ≠ v)
        have hcardQ : Fintype.card Q = n - 1 := by
          have heq : (Finset.univ.filter (· ≠ v)) = Finset.univ.erase v := by ext x; simp
          rw [Fintype.card_subtype, heq, Finset.card_erase_of_mem (Finset.mem_univ v),
            Finset.card_univ, hkW]
        have hcompQ : @Order.comparabilityGraph Q PQ₁ = @Order.comparabilityGraph Q PQ₂ := by
          ext x y
          exact (congrFun (congrFun (congrArg SimpleGraph.Adj hcompW) x.1) y.1).to_iff
        have hprimeQ₁ : ∀ M : Set Q, IsModule (@Order.comparabilityGraph Q PQ₁) M →
            Nontrivial M → M = Set.univ := by
          have hind_eq : GW.induce {x : W | x ≠ v} = @Order.comparabilityGraph Q PQ₁ := by
            dsimp only [GW]; ext ⟨x, hx⟩ ⟨y, hy⟩
            simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
              Order.comparabilityGraph_adj]
            exact or_congr (@Subtype.mk_lt_mk W Q₁.toLT (· ≠ v) x y hx hy).symm
              (@Subtype.mk_lt_mk W Q₁.toLT (· ≠ v) y x hy hx).symm
          rw [← hind_eq]; exact hv_prime
        have hntW : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨w₀, hw₀⟩ := exists_ne v
        rcases ih (n - 1) (by omega) (by omega) PQ₁ PQ₂ hcardQ hcompQ hprimeQ₁ with
          hsub_same | hsub_dual
        · have hH'_star : ∀ a b : W, H'.Adj a b → a = v ∨ b = v := by
            intro a b hab
            by_contra hneither
            push Not at hneither
            rcases hab.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hle2 : PQ₂.le ⟨b, hneither.2⟩ ⟨a, hneither.1⟩ :=
                @le_of_lt W Q₂.toPreorder b a h2
              exact @lt_asymm W Q₁.toPreorder a b h1 (@lt_of_le_of_ne W Q₁ b a
                ((hsub_same ⟨b, hneither.2⟩ ⟨a, hneither.1⟩).mp hle2)
                (@ne_of_lt W Q₁.toPreorder a b h1).symm)
            · have hle2 : PQ₂.le ⟨a, hneither.1⟩ ⟨b, hneither.2⟩ :=
                @le_of_lt W Q₂.toPreorder a b h2
              exact @lt_asymm W Q₁.toPreorder b a h1 (@lt_of_le_of_ne W Q₁ a b
                ((hsub_same ⟨a, hneither.1⟩ ⟨b, hneither.2⟩).mp hle2)
                (@ne_of_lt W Q₁.toPreorder b a h1).symm)
          have hall_H' : ∀ w : W, w ≠ v → H'.Adj v w := by
            intro w hwv
            rcases hH'_conn v w with ⟨p⟩
            have hlast : ∀ (k : ℕ) {a b : W} (q : H'.Walk a b),
                q.length = k → a = v → b ≠ v → H'.Adj v b := by
              intro k
              induction k using Nat.strong_induction_on with
              | ind k ih =>
                intro a b q hlen ha hb
                cases q with
                | nil => exact absurd ha hb
                | @cons a x b hax q' =>
                  by_cases hxv : x = v
                  · exact ih q'.length (by simp [← hlen]) q' rfl hxv hb
                  · cases q' with
                    | nil => exact ha ▸ hax
                    | @cons _ y _ hxy q'' =>
                      have hyv : y = v := (hH'_star x y hxy).resolve_left hxv
                      exact ih q''.length (by simp [← hlen]) q'' rfl hyv hb
            exact hlast p.length p rfl rfl hwv
          rcases hH_conn v w₀ with ⟨p⟩
          cases p with
          | nil => exact absurd rfl hw₀
          | @cons _ x _ hvx _ =>
            have hxv : x ≠ v := fun h ↦ H.loopless.irrefl v (h ▸ hvx)
            have hvx' := hall_H' x hxv
            rcases hvx.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hvx'.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · exact lt2_irrefl v (lt2_trans h2 h4)
            · exact lt1_irrefl v (lt1_trans h1 h3)
            · exact lt1_irrefl v (lt1_trans h3 h1)
            · exact lt2_irrefl v (lt2_trans h4 h2)
        · have hH_star : ∀ a b : W, H.Adj a b → a = v ∨ b = v := by
            intro a b hab
            by_contra hneither
            push Not at hneither
            rcases hab.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hle2 : PQ₂.le ⟨a, hneither.1⟩ ⟨b, hneither.2⟩ :=
                @le_of_lt W Q₂.toPreorder a b h2
              exact @lt_asymm W Q₁.toPreorder a b h1 (@lt_of_le_of_ne W Q₁ b a
                ((hsub_dual ⟨a, hneither.1⟩ ⟨b, hneither.2⟩).mp hle2)
                (@ne_of_lt W Q₁.toPreorder a b h1).symm)
            · have hle2 : PQ₂.le ⟨b, hneither.2⟩ ⟨a, hneither.1⟩ :=
                @le_of_lt W Q₂.toPreorder b a h2
              exact @lt_asymm W Q₁.toPreorder b a h1 (@lt_of_le_of_ne W Q₁ a b
                ((hsub_dual ⟨b, hneither.2⟩ ⟨a, hneither.1⟩).mp hle2)
                (@ne_of_lt W Q₁.toPreorder b a h1).symm)
          have hall_H : ∀ w : W, w ≠ v → H.Adj v w := by
            intro w hwv
            rcases hH_conn v w with ⟨p⟩
            have hlast : ∀ (k : ℕ) {a b : W} (q : H.Walk a b),
                q.length = k → a = v → b ≠ v → H.Adj v b := by
              intro k
              induction k using Nat.strong_induction_on with
              | ind k ih =>
                intro a b q hlen ha hb
                cases q with
                | nil => exact absurd ha hb
                | @cons a x b hax q' =>
                  by_cases hxv : x = v
                  · exact ih q'.length (by simp [← hlen]) q' rfl hxv hb
                  · cases q' with
                    | nil => exact ha ▸ hax
                    | @cons _ y _ hxy q'' =>
                      have hyv : y = v := (hH_star x y hxy).resolve_left hxv
                      exact ih q''.length (by simp [← hlen]) q'' rfl hyv hb
            exact hlast p.length p rfl rfl hwv
          rcases hH'_conn v w₀ with ⟨p⟩
          cases p with
          | nil => exact absurd rfl hw₀
          | @cons _ x _ hvx' _ =>
            have hxv : x ≠ v := fun h ↦ H'.loopless.irrefl v (h ▸ hvx')
            have hvx := hall_H x hxv
            rcases hvx.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hvx'.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · exact lt2_irrefl v (lt2_trans h2 h4)
            · exact lt1_irrefl v (lt1_trans h1 h3)
            · exact lt1_irrefl v (lt1_trans h3 h1)
            · exact lt2_irrefl v (lt2_trans h4 h2)
      · let Q := {x : W // x ≠ u ∧ x ≠ v}
        let PQ₁ : PartialOrder Q := @Subtype.partialOrder W Q₁ (fun x ↦ x ≠ u ∧ x ≠ v)
        let PQ₂ : PartialOrder Q := @Subtype.partialOrder W Q₂ (fun x ↦ x ≠ u ∧ x ≠ v)
        have hcardQ : Fintype.card Q = n - 2 := by
          have heq : (Finset.univ.filter (fun x : W ↦ x ≠ u ∧ x ≠ v)) =
              (Finset.univ.erase u).erase v := by
            ext x; simp [and_comm]
          rw [Fintype.card_subtype, heq,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hkW]
          omega
        have hcompQ : @Order.comparabilityGraph Q PQ₁ = @Order.comparabilityGraph Q PQ₂ := by
          ext x y
          exact (congrFun (congrFun (congrArg SimpleGraph.Adj hcompW) x.1) y.1).to_iff
        have h_two_del_absurd : ∀ (R₂ : PartialOrder W),
            @Order.comparabilityGraph W Q₁ = @Order.comparabilityGraph W R₂ →
            (∀ x y : Q, R₂.le x y ↔ Q₁.le x y) →
            (∀ a b : W, R₂.le a b ↔ Q₁.le a b) := by
          intro R₂ hcompR hagreeQ
          by_contra hnot_eq
          let rlt2 : W → W → Prop := @LT.lt W R₂.toLT
          have rlt2_trans : ∀ {a b c : W}, rlt2 a b → rlt2 b c → rlt2 a c :=
            @lt_trans W R₂.toPreorder
          have rlt2_irrefl : ∀ a : W, ¬ rlt2 a a := @lt_irrefl W R₂.toPreorder
          have lt1_asymm : ∀ {a b : W}, lt1 a b → ¬ lt1 b a := @lt_asymm W Q₁.toPreorder
          have rlt2_asymm : ∀ {a b : W}, rlt2 a b → ¬ rlt2 b a := @lt_asymm W R₂.toPreorder
          have rle1_of_lt : ∀ {a b : W}, lt1 a b → Q₁.le a b := @le_of_lt W Q₁.toPreorder
          have rle2_of_lt : ∀ {a b : W}, rlt2 a b → R₂.le a b := @le_of_lt W R₂.toPreorder
          have rlt1_of_le_ne : ∀ {a b : W}, Q₁.le a b → a ≠ b → lt1 a b := @lt_of_le_of_ne W Q₁
          have rlt2_of_le_ne : ∀ {a b : W}, R₂.le a b → a ≠ b → rlt2 a b := @lt_of_le_of_ne W R₂
          have hG_r2 : ∀ a b : W, GW.Adj a b ↔ rlt2 a b ∨ rlt2 b a := fun a b ↦
            (congrFun (congrFun (congrArg SimpleGraph.Adj hcompR) a) b).to_iff
          let K : SimpleGraph W :=
            { Adj := fun a b ↦ GW.Adj a b ∧ ((lt1 a b ∧ rlt2 a b) ∨ (lt1 b a ∧ rlt2 b a)),
              symm := ⟨fun _ _ ⟨hadj, hor⟩ ↦ ⟨hadj.symm, hor.symm⟩⟩,
              loopless := ⟨fun a ⟨hadj, _⟩ ↦ GW.loopless.irrefl a hadj⟩ }
          let K' : SimpleGraph W :=
            { Adj := fun a b ↦ GW.Adj a b ∧ ((lt1 a b ∧ rlt2 b a) ∨ (lt1 b a ∧ rlt2 a b)),
              symm := ⟨fun _ _ ⟨hadj, hor⟩ ↦ ⟨hadj.symm, hor.symm⟩⟩,
              loopless := ⟨fun a ⟨hadj, _⟩ ↦ GW.loopless.irrefl a hadj⟩ }
          have hG_to_K : ∀ a b : W, GW.Adj a b → K.Adj a b ∨ K'.Adj a b := by
            intro a b hab
            rcases (hG_iff1 a b).mp hab with h1 | h1 <;> rcases (hG_r2 a b).mp hab with h2 | h2
            · exact Or.inl ⟨hab, Or.inl ⟨h1, h2⟩⟩
            · exact Or.inr ⟨hab, Or.inl ⟨h1, h2⟩⟩
            · exact Or.inr ⟨hab, Or.inr ⟨h1, h2⟩⟩
            · exact Or.inl ⟨hab, Or.inr ⟨h1, h2⟩⟩
          have hsep_K : ∀ a b c : W, K.Adj a b → K'.Adj a c → GW.Adj b c := by
            intro a b c ⟨_, hK⟩ ⟨_, hK'⟩
            rcases hK with ⟨hab1, hab2⟩ | ⟨hba1, hba2⟩ <;>
            rcases hK' with ⟨hac1, hca2⟩ | ⟨hca1, hac2⟩
            · exact (hG_r2 b c).mpr (Or.inr (rlt2_trans hca2 hab2))
            · exact (hG_iff1 b c).mpr (Or.inr (lt1_trans hca1 hab1))
            · exact (hG_iff1 b c).mpr (Or.inl (lt1_trans hba1 hac1))
            · exact (hG_r2 b c).mpr (Or.inl (rlt2_trans hba2 hac2))
          have hexK' : ∃ u₁ v₁ : W, K'.Adj u₁ v₁ := by
            by_contra hno; push Not at hno; apply hnot_eq; intro a b
            by_cases hab_eq : a = b
            · subst hab_eq; exact ⟨fun _ ↦ Q₁.le_refl a, fun _ ↦ R₂.le_refl a⟩
            constructor
            · intro hab2
              have hadj := (hG_r2 a b).mpr (Or.inl (rlt2_of_le_ne hab2 hab_eq))
              rcases (hG_to_K a b hadj).resolve_right (hno a b) with ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
              · exact rle1_of_lt h1
              · exact absurd (rlt2_trans (rlt2_of_le_ne hab2 hab_eq) h2) (rlt2_irrefl a)
            · intro hab1
              have hadj := (hG_iff1 a b).mpr (Or.inl (rlt1_of_le_ne hab1 hab_eq))
              rcases (hG_to_K a b hadj).resolve_right (hno a b) with ⟨_, ⟨_, h2⟩ | ⟨h1, _⟩⟩
              · exact rle2_of_lt h2
              · exact absurd (lt1_trans (rlt1_of_le_ne hab1 hab_eq) h1) (lt1_irrefl a)
          have hK'_conn : ∀ a b : W, K'.Reachable a b := by
            obtain ⟨u₁, v₁, huv₁⟩ := hexK'
            have huniv : {w : W | K'.Reachable u₁ w} = Set.univ := by
              refine hprimeW _ ?_ ⟨⟨⟨u₁, Reachable.refl _⟩, ⟨v₁, huv₁.reachable⟩,
                fun h ↦ K'.loopless.irrefl u₁ (Subtype.mk.inj h ▸ huv₁)⟩⟩
              intro z hz
              by_cases hex_adj : ∃ w ∈ {w : W | K'.Reachable u₁ w}, GW.Adj z w
              · left; obtain ⟨w, hw, hzw⟩ := hex_adj
                have hzK : K.Adj z w :=
                  (hG_to_K z w hzw).resolve_right (fun hK' ↦ hz (hw.trans hK'.symm.reachable))
                intro w' hw'; rcases hw.symm.trans hw' with ⟨p⟩
                have hstep : ∀ {a b : W} (q : K'.Walk a b),
                    a ∈ {w : W | K'.Reachable u₁ w} → K.Adj z a → K.Adj z b := by
                  intro a b q; induction q with
                  | nil => exact fun _ h ↦ h
                  | @cons a b c hab q' ih =>
                    intro ha hza; have hzb : GW.Adj z b := hsep_K a z b hza.symm hab
                    exact ih (ha.trans hab.reachable) ((hG_to_K z b hzb).resolve_right
                      (fun hK' ↦ hz (ha.trans (hab.reachable.trans hK'.symm.reachable))))
                exact (hstep p hw hzK).1
              · right; push Not at hex_adj; exact hex_adj
            intro a b
            exact (huniv ▸ Set.mem_univ a : a ∈ {w | K'.Reachable u₁ w}).symm.trans
              (huniv ▸ Set.mem_univ b : b ∈ {w | K'.Reachable u₁ w})
          have hK'_star : ∀ a b : W, K'.Adj a b → (a = u ∨ a = v) ∨ (b = u ∨ b = v) := by
            intro a b hab; by_contra hneither; push Not at hneither
            rcases hab.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact lt1_asymm h1 (@lt_of_le_of_ne W Q₁ b a
                ((hagreeQ ⟨b, hneither.2⟩ ⟨a, hneither.1⟩).mp (@rle2_of_lt b a h2))
                (@ne_of_lt W Q₁.toPreorder a b h1).symm)
            · exact lt1_asymm h1 (@lt_of_le_of_ne W Q₁ a b
                ((hagreeQ ⟨a, hneither.1⟩ ⟨b, hneither.2⟩).mp (@rle2_of_lt a b h2))
                (@ne_of_lt W Q₁.toPreorder b a h1).symm)
          let inQ : W → Prop := fun z ↦ z ≠ u ∧ z ≠ v
          let S_of : PartialOrder W → PartialOrder W → W → Set W := fun R₁ R₂ p ↦
            {z | inQ z ∧ R₁.lt p z ∧ R₂.lt z p}
          let S₁ : W → Set W := S_of Q₁ R₂
          let S₂ : W → Set W := S_of R₂ Q₁
          have hQ_cov : ∀ z : W, inQ z → z ∈ S₁ u ∪ S₂ u ∪ S₁ v ∪ S₂ v := by
            intro z hz
            have hreach := hK'_conn z u
            rcases hreach with ⟨p⟩
            cases p with
            | nil => exact absurd rfl hz.1
            | @cons _ w _ hzw _ =>
              rcases hK'_star z w hzw with hzuv | (rfl | rfl)
              · exact absurd hzuv (not_or.mpr hz)
              · rcases hzw.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl (Or.inl (Or.inr ⟨hz, h2, h1⟩))
                · exact Or.inl (Or.inl (Or.inl ⟨hz, h1, h2⟩))
              · rcases hzw.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inr ⟨hz, h2, h1⟩
                · exact Or.inl (Or.inr ⟨hz, h1, h2⟩)
          have hS_mod : ∀ (R₁ R₂ : PartialOrder W),
              (∀ a b, GW.Adj a b ↔ R₁.lt a b ∨ R₁.lt b a) →
              (∀ a b, GW.Adj a b ↔ R₂.lt a b ∨ R₂.lt b a) →
              (∀ a b : Q, R₂.le a.1 b.1 ↔ R₁.le a.1 b.1) →
              ∀ p : W, ∀ x ∈ S_of R₁ R₂ p, ∀ y ∈ S_of R₁ R₂ p, ∀ z : W,
              inQ z → z ∉ S_of R₁ R₂ p → (GW.Adj z x ↔ GW.Adj z y) := by
            intro R₁ R₂ hG₁ hG₂ hag
            suffices h1 : ∀ p : W, ∀ x ∈ S_of R₁ R₂ p, ∀ y ∈ S_of R₁ R₂ p, ∀ z : W,
                inQ z → z ∉ S_of R₁ R₂ p → GW.Adj z x → GW.Adj z y from
              fun p x hx y hy z hz hzn ↦ ⟨h1 p x hx y hy z hz hzn, h1 p y hy x hx z hz hzn⟩
            intro p x ⟨hxQ, hpx1, hxp2⟩ y ⟨hyQ, hpy1, hyp2⟩ z hz hzn hzx
            rcases (hG₁ z x).mp hzx with hzx1 | hxz1
            · have hzx2 : R₂.lt z x := @lt_of_le_of_ne W R₂ z x
                ((hag ⟨z, hz⟩ ⟨x, hxQ⟩).mpr (@le_of_lt W R₁.toPreorder z x hzx1))
                (@ne_of_lt W R₁.toPreorder z x hzx1)
              have hzp2 : R₂.lt z p := @lt_trans W R₂.toPreorder z x p hzx2 hxp2
              have hzp1 : R₁.lt z p := by
                rcases (hG₁ z p).mp ((hG₂ z p).mpr (Or.inl hzp2)) with h | h
                · exact h
                · exact absurd ⟨hz, h, hzp2⟩ hzn
              exact (hG₁ z y).mpr (Or.inl (@lt_trans W R₁.toPreorder z p y hzp1 hpy1))
            · have hxz2 : R₂.lt x z := @lt_of_le_of_ne W R₂ x z
                ((hag ⟨x, hxQ⟩ ⟨z, hz⟩).mpr (@le_of_lt W R₁.toPreorder x z hxz1))
                (@ne_of_lt W R₁.toPreorder x z hxz1)
              have hpz1 : R₁.lt p z := @lt_trans W R₁.toPreorder p x z hpx1 hxz1
              have hpz2 : R₂.lt p z := by
                rcases (hG₂ p z).mp ((hG₁ p z).mpr (Or.inl hpz1)) with h | h
                · exact h
                · exact absurd ⟨hz, hpz1, h⟩ hzn
              exact (hG₂ z y).mpr (Or.inr (@lt_trans W R₂.toPreorder y p z hyp2 hpz2))
          have hS_le1_or_eq : ∀ X : Set W, (∀ x ∈ X, inQ x) →
              (∀ x ∈ X, ∀ y ∈ X, ∀ z : W, inQ z → z ∉ X → (GW.Adj z x ↔ GW.Adj z y)) →
              (Finset.univ.filter (· ∈ X)).card ≤ 1 ∨ ∀ z : W, inQ z → z ∈ X := by
            intro X hXsub hXmod
            by_cases hle1 : (Finset.univ.filter (· ∈ X)).card ≤ 1
            · exact Or.inl hle1
            · right
              have hunivQ : {x : Q | x.1 ∈ X} = Set.univ := by
                refine huv_prime {x : Q | x.1 ∈ X} ?_ ?_
                · intro ⟨z, hz⟩ hzX
                  by_cases hex : ∃ x ∈ ({x : Q | x.1 ∈ X} : Set Q), GW.Adj z x.1
                  · left; obtain ⟨⟨x, hx⟩, hxX, hzx⟩ := hex
                    intro ⟨y, hy⟩ hyX
                    exact (hXmod x hxX y hyX z hz hzX).mp hzx
                  · right; push Not at hex; intro ⟨y, hy⟩ hyX; exact hex ⟨y, hy⟩ hyX
                · have h1 : 1 < (Finset.univ.filter (· ∈ X)).card := by omega
                  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                  exact ⟨⟨⟨a, hXsub a ha⟩, ha⟩, ⟨⟨b, hXsub b hb⟩, hb⟩,
                    fun h ↦ hab (Subtype.mk.inj (Subtype.mk.inj h))⟩
              intro z hz
              exact (hunivQ ▸ Set.mem_univ (⟨z, hz⟩ : Q) : (⟨z, hz⟩ : Q) ∈ {x : Q | x.1 ∈ X})
          have h_no_full : ∀ (R₁ R₂ : PartialOrder W),
              (∀ a b, GW.Adj a b ↔ R₁.lt a b ∨ R₁.lt b a) →
              (∀ a b, GW.Adj a b ↔ R₂.lt a b ∨ R₂.lt b a) →
              (∀ a b : Q, R₂.le a.1 b.1 ↔ R₁.le a.1 b.1) →
              ∀ p q : W, ((p = u ∧ q = v) ∨ (p = v ∧ q = u)) →
              (∀ z : W, inQ z → z ∈ S_of R₁ R₂ p) → False := by
            intro R₁ R₂ hG₁ hG₂ hag p q hpq hall
            have hpq_ne : p ≠ q := by
              rcases hpq with ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩
              · rw [hp_eq, hq_eq]; exact huv
              · rw [hp_eq, hq_eq]; exact huv.symm
            have hinQ_iff : ∀ z : W, inQ z ↔ z ≠ p ∧ z ≠ q := by
              intro z; rcases hpq with ⟨hp_eq, hq_eq⟩ | ⟨hp_eq, hq_eq⟩
              · rw [hp_eq, hq_eq]
              · rw [hp_eq, hq_eq]; exact and_comm
            have hp_all_Q : ∀ z : W, inQ z → GW.Adj p z := fun z hz ↦
              (hG₁ p z).mpr (Or.inl (hall z hz).2.1)
            have hcard_inQ : (Finset.univ.filter inQ).card = n - 2 := by
              simpa [inQ, Q, Fintype.card_subtype] using hcardQ
            have hQ_not_mod :
                ∃ x₁ : W, inQ x₁ ∧ ∃ x₂ : W, inQ x₂ ∧ GW.Adj q x₁ ∧ ¬ GW.Adj q x₂ := by
              by_contra hmodQ; push Not at hmodQ
              have huniv : ({z : W | inQ z} : Set W) = Set.univ := by
                refine hprimeW ({z : W | inQ z} : Set W) ?_ ?_
                · intro z hz
                  have hz' : z = p ∨ z = q := by
                    have h := (hinQ_iff z).not.mp hz; push Not at h
                    by_cases hzp : z = p
                    · exact Or.inl hzp
                    · exact Or.inr (h hzp)
                  rcases hz' with hzp | hzq
                  · left; intro x hx; rw [hzp]; exact hp_all_Q x hx
                  · rw [hzq]
                    by_cases hex : ∃ x : W, inQ x ∧ GW.Adj q x
                    · left; obtain ⟨x, hx, hqx⟩ := hex; intro y hy; exact hmodQ x hx y hy hqx
                    · right; push Not at hex; intro y hy; exact hex y hy
                · have h1 : 1 < (Finset.univ.filter inQ).card := by omega
                  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (Subtype.mk.inj h)⟩
              have hp_in : p ∈ ({z : W | inQ z} : Set W) := huniv ▸ Set.mem_univ p
              exact absurd hp_in (fun h ↦ ((hinQ_iff p).mp h).1 rfl)
            obtain ⟨x₁, hx₁, x₂, hx₂, hqx₁, hnqx₂⟩ := hQ_not_mod
            have hpq_adj : GW.Adj p q := by
              by_cases hx1q : R₁.lt x₁ q
              · exact (hG₁ p q).mpr (Or.inl (@lt_trans W R₁.toPreorder p x₁ q
                  (hall x₁ hx₁).2.1 hx1q))
              · by_cases hqx2 : R₂.lt q x₁
                · exact (hG₂ p q).mpr (Or.inr (@lt_trans W R₂.toPreorder q x₁ p
                    hqx2 (hall x₁ hx₁).2.2))
                · have hqx1 : R₁.lt q x₁ := ((hG₁ q x₁).mp hqx₁).resolve_right hx1q
                  have hx1q2 : R₂.lt x₁ q := ((hG₂ q x₁).mp hqx₁).resolve_left hqx2
                  have hSq_le1 : (Finset.univ.filter (· ∈ S_of R₁ R₂ q)).card ≤ 1 := by
                    rcases hS_le1_or_eq (S_of R₁ R₂ q) (fun _ h ↦ h.1)
                        (hS_mod R₁ R₂ hG₁ hG₂ hag q) with hle | hallq
                    · convert hle
                    · exfalso; exact hnqx₂ ((hG₁ q x₂).mpr (Or.inl (hallq x₂ hx₂).2.1))
                  have hSq_eq : ∀ z ∈ S_of R₁ R₂ q, z = x₁ := by
                    intro z hz
                    by_contra hne
                    have hlt : 1 < (Finset.univ.filter (· ∈ S_of R₁ R₂ q)).card :=
                      Finset.one_lt_card.mpr
                        ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩,
                         x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, ⟨hx₁, hqx1, hx1q2⟩⟩, hne⟩
                    omega
                  have hSq2_empty : ∀ z : W, z ∉ S_of R₂ R₁ q := by
                    intro z ⟨hzQ, hzq2, hqz1⟩
                    have hzx_ne : z ≠ x₁ :=
                      fun h ↦ @lt_asymm W R₁.toPreorder z q hqz1 (h ▸ hqx1)
                    have h1 : R₁.lt z x₁ := @lt_trans W R₁.toPreorder z q x₁ hqz1 hqx1
                    have h2 : R₂.lt x₁ z := @lt_trans W R₂.toPreorder x₁ q z hx1q2 hzq2
                    exact @lt_asymm W R₂.toPreorder x₁ z h2 (@lt_of_le_of_ne W R₂ z x₁
                      ((hag ⟨z, hzQ⟩ ⟨x₁, hx₁⟩).mpr (@le_of_lt W R₁.toPreorder z x₁ h1)) hzx_ne)
                  have hex_y1 : ∃ y₁ : W, inQ y₁ ∧ y₁ ≠ x₁ ∧ GW.Adj x₁ y₁ := by
                    by_contra hnone; push Not at hnone
                    have hunivQ : ({z : Q | z.1 ≠ x₁} : Set Q) = Set.univ := by
                      refine huv_prime _ ?_ ?_
                      · intro ⟨z, hz⟩ hzx₁
                        have hzx₁' : z = x₁ := not_not.mp hzx₁; subst hzx₁'
                        right; intro ⟨y, hy⟩ hyne; exact hnone y hy hyne
                      · have hc : 1 < (Finset.univ.filter fun z : Q ↦ z.1 ≠ x₁).card := by
                          have heq : (Finset.univ.filter fun z : Q ↦ z.1 ≠ x₁) =
                              Finset.univ.erase ⟨x₁, hx₁⟩ := by
                            ext z
                            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                              Finset.mem_erase, ne_eq, and_true]
                            exact not_congr (@Subtype.ext_iff _ _ z ⟨x₁, hx₁⟩).symm
                          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _),
                            Finset.card_univ, hcardQ]; omega
                        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                        exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (Subtype.mk.inj h)⟩
                    exact absurd (hunivQ ▸ Set.mem_univ (⟨x₁, hx₁⟩ : Q) :
                      (⟨x₁, hx₁⟩ : Q) ∈ {z : Q | z.1 ≠ x₁}) (fun h ↦ h rfl)
                  obtain ⟨y₁, hy₁, hyx₁, hxy₁⟩ := hex_y1
                  have hy_not1 : y₁ ∉ S_of R₁ R₂ q := fun h ↦ hyx₁ (hSq_eq y₁ h)
                  rcases (hG₁ x₁ y₁).mp hxy₁ with hxy1 | hyx1
                  · have hxy2 : R₂.lt x₁ y₁ := @lt_of_le_of_ne W R₂ x₁ y₁
                      ((hag ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩).mpr (@le_of_lt W R₁.toPreorder x₁ y₁ hxy1))
                      (@ne_of_lt W R₁.toPreorder x₁ y₁ hxy1)
                    have hqy1 : R₁.lt q y₁ := @lt_trans W R₁.toPreorder q x₁ y₁ hqx1 hxy1
                    have hqy2 : R₂.lt q y₁ := by
                      rcases (hG₂ q y₁).mp ((hG₁ q y₁).mpr (Or.inl hqy1)) with h | h
                      · exact h
                      · exact absurd ⟨hy₁, hqy1, h⟩ hy_not1
                    exact (hG₂ p q).mpr (Or.inr (@lt_trans W R₂.toPreorder q y₁ p
                      hqy2 (hall y₁ hy₁).2.2))
                  · have hyx2 : R₂.lt y₁ x₁ := @lt_of_le_of_ne W R₂ y₁ x₁
                      ((hag ⟨y₁, hy₁⟩ ⟨x₁, hx₁⟩).mpr (@le_of_lt W R₁.toPreorder y₁ x₁ hyx1))
                      (@ne_of_lt W R₁.toPreorder y₁ x₁ hyx1)
                    have hyq2 : R₂.lt y₁ q := @lt_trans W R₂.toPreorder y₁ x₁ q hyx2 hx1q2
                    have hyq1 : R₁.lt y₁ q := by
                      rcases (hG₁ y₁ q).mp ((hG₂ y₁ q).mpr (Or.inl hyq2)) with h | h
                      · exact h
                      · exact absurd ⟨hy₁, h, hyq2⟩ hy_not1
                    exact (hG₁ p q).mpr (Or.inl (@lt_trans W R₁.toPreorder p y₁ q
                      (hall y₁ hy₁).2.1 hyq1))
            have hunivW : ({w : W | w ≠ p} : Set W) = Set.univ := by
              refine hprimeW _ ?_ ?_
              · intro z hz; simp only [Set.mem_ofPred_eq, not_not] at hz; subst hz
                left; intro w hw
                by_cases hwq : w = q
                · subst hwq; exact hpq_adj
                · exact hp_all_Q w ((hinQ_iff w).mpr ⟨hw, hwq⟩)
              · have hc : 1 < (Finset.univ.filter fun w : W ↦ w ≠ p).card := by
                  have heq : (Finset.univ.filter fun w : W ↦ w ≠ p) = Finset.univ.erase p := by
                    ext x; simp
                  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, hkW]
                  omega
                obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (Subtype.mk.inj h)⟩
            exact absurd (hunivW ▸ Set.mem_univ p : p ∈ {w : W | w ≠ p}) (fun h ↦ h rfl)
          have hS1_le1 : ∀ p : W, ((p = u ∧ p ≠ v) ∨ (p = v ∧ p ≠ u)) →
              (Finset.univ.filter (· ∈ S₁ p)).card ≤ 1 := by
            intro p hp
            have hres := hS_le1_or_eq (S₁ p) (fun _ h ↦ h.1)
              (hS_mod Q₁ R₂ hG_iff1 hG_r2 hagreeQ p)
            rcases hres with hle | hall
            · convert hle
            · exfalso
              rcases hp with ⟨hp_eq, _⟩ | ⟨hp_eq, _⟩
              · rw [hp_eq] at hall
                exact h_no_full Q₁ R₂ hG_iff1 hG_r2 hagreeQ u v (Or.inl ⟨rfl, rfl⟩) hall
              · rw [hp_eq] at hall
                exact h_no_full Q₁ R₂ hG_iff1 hG_r2 hagreeQ v u (Or.inr ⟨rfl, rfl⟩) hall
          have hS2_le1 : ∀ p : W, ((p = u ∧ p ≠ v) ∨ (p = v ∧ p ≠ u)) →
              (Finset.univ.filter (· ∈ S₂ p)).card ≤ 1 := by
            intro p hp
            have hagreeQ' : ∀ a b : Q, Q₁.le a.1 b.1 ↔ R₂.le a.1 b.1 :=
              fun a b ↦ (hagreeQ a b).symm
            have hres := hS_le1_or_eq (S₂ p) (fun _ h ↦ h.1)
              (hS_mod R₂ Q₁ hG_r2 hG_iff1 hagreeQ' p)
            rcases hres with hle | hall
            · convert hle
            · exfalso
              rcases hp with ⟨hp_eq, _⟩ | ⟨hp_eq, _⟩
              · rw [hp_eq] at hall
                exact h_no_full R₂ Q₁ hG_r2 hG_iff1 hagreeQ' u v (Or.inl ⟨rfl, rfl⟩) hall
              · rw [hp_eq] at hall
                exact h_no_full R₂ Q₁ hG_r2 hG_iff1 hagreeQ' v u (Or.inr ⟨rfl, rfl⟩) hall
          have hS12_le1 : ∀ p : W, ((p = u ∧ p ≠ v) ∨ (p = v ∧ p ≠ u)) →
              (Finset.univ.filter (· ∈ S₁ p ∪ S₂ p)).card ≤ 1 := by
            intro p hp
            by_cases he1 : (Finset.univ.filter (· ∈ S₁ p)).card = 0
            · have hsub : (Finset.univ.filter (· ∈ S₁ p ∪ S₂ p)) ⊆
                  (Finset.univ.filter (· ∈ S₂ p)) := by
                intro z hz
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union] at hz ⊢
                rcases hz with h1 | h2
                · exfalso
                  have hpos := Finset.card_pos.mpr
                    ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, h1⟩⟩
                  rw [he1] at hpos
                  exact Nat.not_lt_zero _ hpos
                · exact h2
              exact (Finset.card_le_card hsub).trans (hS2_le1 p hp)
            · have hpos1 : 0 < (Finset.univ.filter (· ∈ S₁ p)).card := by omega
              obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp hpos1
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁
              have hsub : (Finset.univ.filter (· ∈ S₁ p ∪ S₂ p)) ⊆
                  (Finset.univ.filter (· ∈ S₁ p)) := by
                intro z hz
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union] at hz ⊢
                rcases hz with h1 | ⟨hzQ, hzp2, hpz1⟩
                · exact h1
                · exfalso
                  have hza_ne : z ≠ a₁ := fun h ↦ lt1_asymm hpz1 (h ▸ ha₁.2.1)
                  have h1 : lt1 z a₁ := lt1_trans hpz1 ha₁.2.1
                  have h2 : rlt2 a₁ z := rlt2_trans ha₁.2.2 hzp2
                  exact rlt2_asymm h2 (rlt2_of_le_ne
                    ((hagreeQ ⟨z, hzQ⟩ ⟨a₁, ha₁.1⟩).mpr (@rle1_of_lt z a₁ h1)) hza_ne)
              exact (Finset.card_le_card hsub).trans (hS1_le1 p hp)
          have hQ_le2 : (Finset.univ.filter inQ).card ≤ 2 := by
            have hsub : (Finset.univ.filter inQ) ⊆
                (Finset.univ.filter (· ∈ S₁ u ∪ S₂ u)) ∪
                (Finset.univ.filter (· ∈ S₁ v ∪ S₂ v)) := by
              intro z hz
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Set.mem_union] at hz ⊢
              rcases hQ_cov z hz with ((h1 | h2) | h3) | h4
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr h2)
              · exact Or.inr (Or.inl h3)
              · exact Or.inr (Or.inr h4)
            have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have hu1 := hS12_le1 u (Or.inl ⟨rfl, huv⟩)
            have hv1 := hS12_le1 v (Or.inr ⟨rfl, huv.symm⟩)
            omega
          have hcard_inQ : (Finset.univ.filter inQ).card = n - 2 := by
            simpa [inQ, Q, Fintype.card_subtype] using hcardQ
          omega
        have hprimeQ : ∀ M : Set Q, IsModule (@Order.comparabilityGraph Q PQ₁) M →
            Nontrivial M → M = Set.univ := by
          have hind_eq : GW.induce {x : W | x ≠ u ∧ x ≠ v} = @Order.comparabilityGraph Q PQ₁ := by
            dsimp only [GW]; ext ⟨x, hx⟩ ⟨y, hy⟩
            simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
              Order.comparabilityGraph_adj]
            exact or_congr (@Subtype.mk_lt_mk W Q₁.toLT (fun x ↦ x ≠ u ∧ x ≠ v) x y hx hy).symm
              (@Subtype.mk_lt_mk W Q₁.toLT (fun x ↦ x ≠ u ∧ x ≠ v) y x hy hx).symm
          rw [← hind_eq]; exact huv_prime
        rcases ih (n - 2) (by omega) (by omega) PQ₁ PQ₂ hcardQ hcompQ hprimeQ with
          hsub_same | hsub_dual
        · exact hsame (h_two_del_absurd Q₂ hcompW (by intro x y; exact hsub_same x y))
        · let Q₂dual : PartialOrder W := @OrderDual.instPartialOrder W Q₂
          have hcomp_dual :
              @Order.comparabilityGraph W Q₁ = @Order.comparabilityGraph W Q₂dual := by
            rw [hcompW]; ext a b; simp only [Order.comparabilityGraph_adj]; exact or_comm
          exact hdual (fun u v ↦
            h_two_del_absurd Q₂dual hcomp_dual (by intro x y; exact hsub_dual y x) v u)
    · by_cases hn3 : n = 3
      · have hk3 : Fintype.card W = 3 := by rw [← hn3]; exact hkW
        let e : Fin 3 ≃ W := (Fintype.equivFinOfCardEq hk3).symm
        let a := e 0; let b := e 1; let c := e 2
        have hab : a ≠ b := e.injective.ne (by decide)
        have hac : a ≠ c := e.injective.ne (by decide)
        have hbc : b ≠ c := e.injective.ne (by decide)
        have hall3 : ∀ x : W, x = a ∨ x = b ∨ x = c := by
          intro x
          have hx : e (e.symm x) = x := e.apply_symm_apply x
          rcases hi_eq : e.symm x with ⟨i, hi⟩
          rw [hi_eq] at hx
          match i with
          | 0 => left; exact hx.symm
          | 1 => right; left; exact hx.symm
          | 2 => right; right; exact hx.symm
        have hmod_pair : ∀ u v w : W, u ≠ v → u ≠ w → v ≠ w →
            (∀ x : W, x = u ∨ x = v ∨ x = w) → (GW.Adj u v ↔ GW.Adj u w) → False := by
          intro u v w huv huw hvw hall hiff
          have huniv : ({v, w} : Set W) = Set.univ := by
            refine hprimeW {v, w} ?_ ⟨⟨⟨v, Or.inl rfl⟩, ⟨w, Or.inr rfl⟩,
              fun h ↦ hvw (Subtype.mk.inj h)⟩⟩
            intro z hz
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
            have hzu : z = u := by
              rcases hall z with rfl | rfl | rfl
              · rfl
              · exact absurd rfl hz.1
              · exact absurd rfl hz.2
            subst hzu
            by_cases hzv : GW.Adj z v
            · left; intro x hx; rcases hx with rfl | rfl; exacts [hzv, hiff.mp hzv]
            · right; intro x hx; rcases hx with rfl | rfl
              exacts [hzv, fun hzw ↦ hzv (hiff.mpr hzw)]
          have hu_mem : u ∈ ({v, w} : Set W) := huniv ▸ Set.mem_univ u
          simp [huv, huw] at hu_mem
        by_cases h1 : GW.Adj a b <;> by_cases h2 : GW.Adj a c <;> by_cases h3 : GW.Adj b c
        · exact hmod_pair a b c hab hac hbc hall3 (iff_of_true h1 h2)
        · exact hmod_pair a b c hab hac hbc hall3 (iff_of_true h1 h2)
        · exact hmod_pair b a c hab.symm hbc hac
            (fun x ↦ by rcases hall3 x with rfl | rfl | rfl <;> tauto)
            (iff_of_true h1.symm h3)
        · exact hmod_pair c a b hac.symm hbc.symm hab
            (fun x ↦ by rcases hall3 x with rfl | rfl | rfl <;> tauto)
            (iff_of_false (fun h ↦ h2 h.symm) (fun h ↦ h3 h.symm))
        · exact hmod_pair c a b hac.symm hbc.symm hab
            (fun x ↦ by rcases hall3 x with rfl | rfl | rfl <;> tauto)
            (iff_of_true h2.symm h3.symm)
        · exact hmod_pair b a c hab.symm hbc hac
            (fun x ↦ by rcases hall3 x with rfl | rfl | rfl <;> tauto)
            (iff_of_false (fun h ↦ h1 h.symm) h3)
        · exact hmod_pair a b c hab hac hbc hall3 (iff_of_false h1 h2)
        · exact hmod_pair a b c hab hac hbc hall3 (iff_of_false h1 h2)
      · have hn45 : n = 4 ∨ n = 5 := by omega
        have hconn_edges : ∀ (K : SimpleGraph W), (∀ u v : W, K.Reachable u v) →
            n - 1 ≤ (Finset.univ.filter fun p : Sym2 W ↦ p ∈ K.edgeSet).card := by
          intro K hK
          have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
          obtain ⟨v₀⟩ := hne
          suffices h : ∀ (k : ℕ), k ≤ n →
              ∃ S : Finset W, S.card = k ∧
                k - 1 ≤ (Finset.univ.filter fun p : Sym2 W ↦ p ∈ K.edgeSet ∧ ∀ x ∈ p, x ∈ S).card by
            obtain ⟨S, _, hSedges⟩ := h n le_rfl
            refine hSedges.trans (Finset.card_le_card fun p hp ↦ ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact hp.1
          intro k hk
          induction k with
          | zero => exact ⟨∅, rfl, by simp⟩
          | succ k ih =>
            rcases eq_or_ne k 0 with rfl | hk0
            · exact ⟨{v₀}, Finset.card_singleton v₀, by simp⟩
            obtain ⟨S, hScard, hSedges⟩ := ih (by omega)
            have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
            have hSc_ne : (Finset.univ \ S).Nonempty := by
              rw [Finset.sdiff_nonempty]
              intro hsub
              have := Finset.card_le_card hsub
              rw [Finset.card_univ, hkW] at this
              omega
            obtain ⟨u₀, hu₀⟩ := hS_ne
            obtain ⟨w₀, hw₀⟩ := hSc_ne
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hw₀
            have hex_cross : ∃ u ∈ S, ∃ w ∉ S, K.Adj u w := by
              rcases hK u₀ w₀ with ⟨p⟩
              have hwalk : ∀ {a b : W} (q : K.Walk a b), a ∈ S → b ∉ S →
                  ∃ u ∈ S, ∃ w ∉ S, K.Adj u w := by
                intro a b q
                induction q with
                | nil => intro ha hb; exact absurd ha hb
                | @cons a x b hax q' ihq =>
                  intro ha hb
                  by_cases hx : x ∈ S
                  · exact ihq hx hb
                  · exact ⟨a, ha, x, hx, hax⟩
              exact hwalk p hu₀ hw₀
            obtain ⟨u, huS, w, hwS, huw⟩ := hex_cross
            refine ⟨insert w S, by rw [Finset.card_insert_of_notMem hwS, hScard], ?_⟩
            have hmem_new : s(u, w) ∈ Finset.univ.filter
                (fun p : Sym2 W ↦ p ∈ K.edgeSet ∧ ∀ x ∈ p, x ∈ insert w S) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet,
                Sym2.mem_iff, forall_eq_or_imp, forall_eq]
              exact ⟨huw, Finset.mem_insert_of_mem huS, Finset.mem_insert_self w S⟩
            have hnot_old : s(u, w) ∉ Finset.univ.filter
                (fun p : Sym2 W ↦ p ∈ K.edgeSet ∧ ∀ x ∈ p, x ∈ S) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet,
                Sym2.mem_iff, forall_eq_or_imp, forall_eq, not_and]
              exact fun _ _ hw ↦ hwS hw
            have hsub_old : (Finset.univ.filter fun p : Sym2 W ↦ p ∈ K.edgeSet ∧ ∀ x ∈ p, x ∈ S) ⊆
                (Finset.univ.filter fun p : Sym2 W ↦
                  p ∈ K.edgeSet ∧ ∀ x ∈ p, x ∈ insert w S).erase s(u, w) := by
              intro p hp
              rw [Finset.mem_erase]
              refine ⟨fun heq ↦ hnot_old (heq ▸ hp), ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              exact ⟨hp.1, fun x hx ↦ Finset.mem_insert_of_mem (hp.2 x hx)⟩
            have hcard_erase := Finset.card_le_card hsub_old
            rw [Finset.card_erase_of_mem hmem_new] at hcard_erase
            have hd1 : 1 ≤ (Finset.univ.filter fun p : Sym2 W ↦
                p ∈ K.edgeSet ∧ ∀ x ∈ p, x ∈ insert w S).card :=
              Finset.card_pos.mpr ⟨s(u, w), hmem_new⟩
            have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
            omega
        have hEH := hconn_edges H hH_conn
        have hEH' := hconn_edges H' hH'_conn
        have hdisj : Disjoint (Finset.univ.filter fun p : Sym2 W ↦ p ∈ H.edgeSet)
            (Finset.univ.filter fun p : Sym2 W ↦ p ∈ H'.edgeSet) := by
          rw [Finset.disjoint_filter]
          intro p _ hpH hpH'
          induction p using Sym2.ind with | _ a b =>
          simp only [SimpleGraph.mem_edgeSet, H, H'] at hpH hpH'
          rcases hpH.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hpH'.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact lt2_irrefl a (lt2_trans h2 h4)
          · exact lt1_irrefl a (lt1_trans h1 h3)
          · exact lt1_irrefl a (lt1_trans h3 h1)
          · exact lt2_irrefl a (lt2_trans h4 h2)
        have hcard_nondiag :
            (Finset.univ.filter fun p : Sym2 W ↦ ¬ p.IsDiag).card = n.choose 2 := by
          have h1 : Fintype.card {p : Sym2 W // ¬ p.IsDiag} = (Fintype.card W).choose 2 :=
            Sym2.card_subtype_not_diag
          rw [Fintype.card_subtype, hkW] at h1
          exact h1
        let AllPairs := Finset.univ.filter fun p : Sym2 W ↦ ¬ p.IsDiag
        let EdgeUnion := (Finset.univ.filter fun p : Sym2 W ↦ p ∈ H.edgeSet) ∪
          (Finset.univ.filter fun p : Sym2 W ↦ p ∈ H'.edgeSet)
        have hEU_sub : EdgeUnion ⊆ AllPairs := by
          intro p hp
          simp only [EdgeUnion, AllPairs, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and] at hp ⊢
          rcases hp with hpH | hpH'
          · exact H.not_isDiag_of_mem_edgeSet hpH
          · exact H'.not_isDiag_of_mem_edgeSet hpH'
        have hEU_card : 2 * (n - 1) ≤ EdgeUnion.card := by
          dsimp only [EdgeUnion]
          rw [Finset.card_union_of_disjoint hdisj]
          have h1 : n - 1 ≤ (Finset.univ.filter fun p : Sym2 W ↦ p ∈ H.edgeSet).card := by
            convert hEH
          have h2 : n - 1 ≤ (Finset.univ.filter fun p : Sym2 W ↦ p ∈ H'.edgeSet).card := by
            convert hEH'
          omega
        let Rem := AllPairs \ EdgeUnion
        have hRem_card : Rem.card ≤ 2 := by
          have hsum := Finset.card_sdiff_add_card_eq_card hEU_sub
          have hchoose : n.choose 2 ≤ 2 * (n - 1) + 2 := by rcases hn45 with rfl | rfl <;> decide
          change Rem.card + EdgeUnion.card = AllPairs.card at hsum
          change AllPairs.card = n.choose 2 at hcard_nondiag
          omega
        have hRem_spec : ∀ a b : W, a ≠ b → s(a, b) ∉ Rem → GW.Adj a b := by
          intro a b hab hnot
          have hall_mem : s(a, b) ∈ AllPairs := by simp [AllPairs, hab]
          have hEU_mem : s(a, b) ∈ EdgeUnion := by
            by_contra hnotEU
            exact hnot (Finset.mem_sdiff.mpr ⟨hall_mem, hnotEU⟩)
          simp only [EdgeUnion, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and] at hEU_mem
          rcases hEU_mem with hpH | hpH'
          · exact hpH.1
          · exact hpH'.1
        have hpair_mod : ∀ a b : W, a ≠ b →
            (∀ z : W, z ≠ a → z ≠ b → s(z, a) ∉ Rem ∧ s(z, b) ∉ Rem) →
            False := by
          intro a b hab hgood
          have huniv : ({a, b} : Set W) = Set.univ := by
            refine hprimeW {a, b} ?_ ⟨⟨⟨a, Or.inl rfl⟩, ⟨b, Or.inr rfl⟩,
              fun h ↦ hab (Subtype.mk.inj h)⟩⟩
            intro z hz
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
            left; intro x hx; rcases hx with hxa | hxb
            · rw [hxa]; exact hRem_spec z a hz.1 (hgood z hz.1 hz.2).1
            · rw [hxb]; exact hRem_spec z b hz.2 (hgood z hz.1 hz.2).2
          have hle2 : Fintype.card W ≤ 2 := by
            have hsub : ∀ x : W, x = a ∨ x = b := fun x ↦ by
              simpa using (huniv ▸ Set.mem_univ x : x ∈ ({a, b} : Set W))
            simpa using Fintype.card_le_of_injective
              (fun x : W ↦ if x = a then (0 : Fin 2) else 1)
              (fun x y hxy ↦ by rcases hsub x with rfl | rfl <;> rcases hsub y with rfl | rfl <;>
                simp [hab.symm] at hxy ⊢)
          omega
        rcases eq_or_ne Rem.card 0 with hR0 | hRpos
        · rw [Finset.card_eq_zero] at hR0
          have hntW : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          obtain ⟨a, b, hab⟩ := hntW.exists_pair_ne
          exact hpair_mod a b hab fun _ _ _ ↦ by simp [hR0]
        · obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < Rem.card)
          induction p₁ using Sym2.ind with | _ a b =>
          have hab : a ≠ b := by
            have h1 := (Finset.mem_sdiff.mp hp₁).1
            simp only [AllPairs, Finset.mem_filter, Finset.mem_univ, true_and,
              Sym2.mk_isDiag_iff] at h1
            exact h1
          by_cases hR1 : Rem.card = 1
          · rw [Finset.card_eq_one] at hR1
            obtain ⟨q₀, hq₀⟩ := hR1
            have hp₁_eq : s(a, b) = q₀ := Finset.mem_singleton.mp (hq₀ ▸ hp₁)
            refine hpair_mod a b hab fun z hza hzb ↦ ?_
            rw [hq₀, Finset.mem_singleton, Finset.mem_singleton, ← hp₁_eq,
              Sym2.eq_iff, Sym2.eq_iff]
            exact ⟨fun h ↦ h.elim (fun h' ↦ hza h'.1) (fun h' ↦ hzb h'.1),
              fun h ↦ h.elim (fun h' ↦ hza h'.1) (fun h' ↦ hzb h'.1)⟩
          · have hR2 : Rem.card = 2 := by omega
            have herase_pos : 0 < (Rem.erase s(a, b)).card := by
              rw [Finset.card_erase_of_mem hp₁]; omega
            obtain ⟨p₂, hp₂_er⟩ := Finset.card_pos.mp herase_pos
            rw [Finset.mem_erase] at hp₂_er
            obtain ⟨hp₂_ne, hp₂⟩ := hp₂_er
            have hRem_eq : Rem = {s(a, b), p₂} := by
              have hsub : ({s(a, b), p₂} : Finset (Sym2 W)) ⊆ Rem :=
                Finset.insert_subset hp₁ (Finset.singleton_subset_iff.mpr hp₂)
              exact (Finset.eq_of_subset_of_card_le hsub
                (by rw [Finset.card_pair hp₂_ne.symm]; omega)).symm
            induction p₂ using Sym2.ind with | _ c d =>
            have hcd : c ≠ d := by
              have h1 := (Finset.mem_sdiff.mp hp₂).1
              simp only [AllPairs, Finset.mem_filter, Finset.mem_univ, true_and,
                Sym2.mk_isDiag_iff] at h1
              exact h1
            have h_share : ∀ x y z : W, x ≠ y → x ≠ z → y ≠ z →
                Rem = {s(x, y), s(x, z)} → False := by
              intro x y z hxy hxz hyz hR_xyz
              have huniv : ({y, z} : Set W) = Set.univ := by
                refine hprimeW {y, z} ?_ ⟨⟨⟨y, Or.inl rfl⟩, ⟨z, Or.inr rfl⟩,
                  fun h ↦ hyz (Subtype.mk.inj h)⟩⟩
                intro w hw
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
                by_cases hwx : w = x
                · subst hwx; right; intro q hq
                  have hqR : s(w, q) ∈ Rem := by
                    rw [hR_xyz]; rcases hq with rfl | rfl <;> simp
                  have hqEU : s(w, q) ∉ EdgeUnion := (Finset.mem_sdiff.mp hqR).2
                  intro hadj
                  rcases hG_to_H_or_H' w q hadj with hH | hH'
                  · exact hqEU (Finset.mem_union_left _
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩))
                  · exact hqEU (Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH'⟩))
                · left; intro q hq
                  have hnotR : s(w, q) ∉ Rem := by
                    rw [hR_xyz, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff]
                    rcases hq with rfl | rfl
                    · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩))
                      · exact hwx h1
                      · exact hw.1 h1
                      · exact hwx h1
                      · exact hw.2 h1
                    · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩))
                      · exact hwx h1
                      · exact hw.1 h1
                      · exact hwx h1
                      · exact hw.2 h1
                  have hwq : w ≠ q := by rcases hq with rfl | rfl; exacts [hw.1, hw.2]
                  exact hRem_spec w q hwq hnotR
              have hx_mem : x ∈ ({y, z} : Set W) := huniv ▸ Set.mem_univ x
              simp [hxy, hxz] at hx_mem
            by_cases hac : a = c
            · subst c; exact h_share a b d hab hcd
                (fun h ↦ hp₂_ne (congrArg (s(a, ·)) h.symm)) hRem_eq
            by_cases had : a = d
            · subst d
              refine h_share a b c hab hac (fun h ↦ hp₂_ne ?_) ?_
              · rw [h, Sym2.eq_swap]
              · rw [hRem_eq]; ext q; simp [Sym2.eq_swap]
            by_cases hbc : b = c
            · subst c; refine h_share b a d hab.symm hcd (fun h ↦ hp₂_ne ?_) ?_
              · rw [h, Sym2.eq_swap]
              · rw [hRem_eq, Sym2.eq_swap]
            by_cases hbd : b = d
            · subst d; refine h_share b a c hab.symm hbc (fun h ↦ hp₂_ne ?_) ?_
              · rw [h, Sym2.eq_swap]
              · rw [hRem_eq, Sym2.eq_swap (a := a) (b := b), Sym2.eq_swap (a := c) (b := b)]
            rcases hn45 with rfl | rfl
            · refine hpair_mod a b hab fun z hza hzb ↦ ?_
              simp only [hRem_eq, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
              refine ⟨?_, ?_⟩
              · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, h2⟩ | ⟨_, h2⟩))
                · exact hza h1
                · exact hzb h1
                · exact had h2
                · exact hac h2
              · rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, h2⟩ | ⟨_, h2⟩))
                · exact hza h1
                · exact hzb h1
                · exact hbd h2
                · exact hbc h2
            · have huniv4 : ({a, b, c, d} : Set W) = Set.univ := by
                refine hprimeW {a, b, c, d} ?_ ⟨⟨⟨a, Or.inl rfl⟩, ⟨b, Or.inr (Or.inl rfl)⟩,
                  fun h ↦ hab (Subtype.mk.inj h)⟩⟩
                intro z hz
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
                left; intro x hx
                have hnotR : s(z, x) ∉ Rem := by
                  rw [hRem_eq, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff]
                  rintro ((⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩))
                  · exact hz.1 rfl
                  · exact hz.2.1 rfl
                  · exact hz.2.2.1 rfl
                  · exact hz.2.2.2 rfl
                have hzx : z ≠ x := by
                  rcases hx with rfl | rfl | rfl | rfl
                  · exact hz.1
                  · exact hz.2.1
                  · exact hz.2.2.1
                  · exact hz.2.2.2
                exact hRem_spec z x hzx hnotR
              have hcard4 : (Finset.univ.filter (· ∈ ({a, b, c, d} : Set W))).card ≤ 4 := by
                have hsub : Finset.univ.filter (· ∈ ({a, b, c, d} : Set W)) ⊆ {a, b, c, d} := by
                  intro x hx
                  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff,
                    Finset.mem_insert, Finset.mem_singleton] using (Finset.mem_filter.mp hx).2
                exact (Finset.card_le_card hsub).trans
                  ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                      (Finset.card_pair hcd).le 1)) 1))
              have huniv_card : (Finset.univ.filter (· ∈ ({a, b, c, d} : Set W))).card = 5 := by
                simp [huniv4, hkW]
              omega

end GallaiOrientation

end Papers.arxiv_2401_01954
