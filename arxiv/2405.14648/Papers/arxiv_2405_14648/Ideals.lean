module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. I. García-García, R. Tapia-Ramos, A.
   Vigneron-Tenorio, "On ideals of affine semigroups and affine semigroups with maximal
   embedding dimension", arXiv:2405.14648, https://arxiv.org/abs/2405.14648. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14648.Basic

/-!
# Ideals of Affine Semigroups and `𝒞`-Semigroup Ideals

This module formalizes Section 1 (`\section{Ideals of affine semigroups}`) of García-García,
Tapia-Ramos, and Vigneron-Tenorio (`arXiv:2405.14648`).

## Main declarations

- `Papers.arxiv_2405_14648.LeRel`: the partial order `x ≤_B y` (`y - x ∈ B`) induced by a subset
  `B ⊆ (Fin p → ℕ)`.
- `Papers.arxiv_2405_14648.IsSemigroupIdeal`, `Papers.arxiv_2405_14648.idealSubmonoid`:
  semigroup ideals `P ⊆ S` (`P + S ⊆ P`) and the associated submonoid `P ∪ {0}`.
- `Papers.arxiv_2405_14648.IsIncomparable`, `Papers.arxiv_2405_14648.idealAddSet`,
  `Papers.arxiv_2405_14648.minimalsLe`, `Papers.arxiv_2405_14648.imsg`: `B`-incomparable sets,
  ideals `X + S`, minimal elements `Minimals_{\leq_B}(X)`, and ideal minimal generating systems.
- `Papers.arxiv_2405_14648.idealAddSet_bijection_ideals`: Theorem 1.
- `Papers.arxiv_2405_14648.imsg_eq_minimalsLe`: Lemma 2.
- `Papers.arxiv_2405_14648.isAffineSemigroup_idealSubmonoid_iff`: Lemma 3.
- `Papers.arxiv_2405_14648.isAffineSemigroup_and_coneOfSet_eq_iff`: Lemma 4.
- `Papers.arxiv_2405_14648.coneOfSet_eq_of_isCSemigroup_idealSubmonoid`: Lemma 5.
- `Papers.arxiv_2405_14648.isCSemigroup_idealSubmonoid_iff`: Proposition 6.

## Source correspondence

Corresponds to Section 1 of `main.tex`
(`arXiv:2405.14648`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_14648

open Function

/-! ### Dickson's Lemma on `Fin p → ℕ` and Partial Order `≤_B` -/

section OrderAndDickson

private lemma removeNth_eq_iff {p : ℕ} (i : Fin (p + 1)) {x y : Fin (p + 1) → ℕ}
    (hi : x i = y i) : Fin.removeNth i x = Fin.removeNth i y ↔ x = y := by
  constructor
  · intro h
    ext j
    refine Fin.succAboveCases i ?_ ?_ j
    · exact hi
    · intro m
      exact congrFun h m
  · rintro rfl
    rfl

private lemma removeNth_le_iff {p : ℕ} (i : Fin (p + 1)) {x y : Fin (p + 1) → ℕ}
    (hi : x i = y i) : Fin.removeNth i x ≤ Fin.removeNth i y ↔ x ≤ y := by
  constructor
  · intro h j
    refine Fin.succAboveCases i ?_ ?_ j
    · exact le_of_eq hi
    · intro m
      exact h m
  · intro h m
    exact h (i.succAbove m)

/-- Dickson's lemma: every componentwise antichain in `Fin p → ℕ` is finite. -/
theorem finite_antichain_pi_nat :
    ∀ (p : ℕ) (A : Set (Fin p → ℕ)), (∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y) → A.Finite
  | 0, A, _ => Set.toFinite A
  | p + 1, A, hanti => by
    by_cases hemp : A = ∅
    · rw [hemp]
      exact Set.finite_empty
    · obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      have hsub : A ⊆ {a₀} ∪
          ⋃ (i : Fin (p + 1)) (k ∈ Finset.range (a₀ i)), {x ∈ A | x i = k} := by
        intro x hx
        by_cases hxa : x = a₀
        · exact Or.inl (Set.mem_singleton_iff.mpr hxa)
        · refine Or.inr ?_
          have hnot_le : ¬ (a₀ ≤ x) := fun hle ↦ hxa (hanti a₀ ha₀ x hx hle).symm
          rw [Pi.le_def] at hnot_le
          push Not at hnot_le
          obtain ⟨i, hi⟩ := hnot_le
          rw [Set.mem_iUnion]
          refine ⟨i, Set.mem_iUnion.mpr ⟨x i, Set.mem_iUnion.mpr
            ⟨Finset.mem_range.mpr hi, hx, rfl⟩⟩⟩
      refine Set.Finite.subset (Set.Finite.union (Set.finite_singleton a₀) ?_) hsub
      refine Set.finite_iUnion fun i ↦ Set.Finite.biUnion (Finset.finite_toSet _) fun k _ ↦ ?_
      let proj : (Fin (p + 1) → ℕ) → (Fin p → ℕ) := Fin.removeNth i
      have hinj : Set.InjOn proj {x ∈ A | x i = k} := by
        rintro x ⟨_, hxi⟩ y ⟨_, hyi⟩ hxy
        exact (removeNth_eq_iff i (hxi.trans hyi.symm)).mp hxy
      have himg_anti : ∀ u ∈ proj '' {x ∈ A | x i = k}, ∀ v ∈ proj '' {x ∈ A | x i = k},
          u ≤ v → u = v := by
        rintro _ ⟨x, ⟨hxA, hxi⟩, rfl⟩ _ ⟨y, ⟨hyA, hyi⟩, rfl⟩ huv
        have hxy : x ≤ y := (removeNth_le_iff i (hxi.trans hyi.symm)).mp huv
        rw [hanti x hxA y hyA hxy]
      exact (finite_antichain_pi_nat p _ himg_anti).of_finite_image hinj

/-- Every subset `Q ⊆ (Fin p → ℕ)` has a finite set of componentwise minimal elements bounding every
element of `Q` from below. -/
theorem exists_finite_minimals_pi_nat :
    ∀ (p : ℕ) (Q : Set (Fin p → ℕ)), ∃ M : Finset (Fin p → ℕ),
      (M : Set (Fin p → ℕ)) ⊆ Q ∧ ∀ q ∈ Q, ∃ m ∈ M, m ≤ q
  | 0, Q => by
    by_cases h0 : (0 : Fin 0 → ℕ) ∈ Q
    · exact ⟨{0}, by simpa using h0, fun q _ ↦ ⟨0, Finset.mem_singleton_self 0,
        fun i ↦ Fin.elim0 i⟩⟩
    · refine ⟨∅, by simp, fun q hq ↦ (h0 ?_).elim⟩
      convert hq
  | p + 1, Q => by
    classical
    by_cases hemp : Q = ∅
    · subst hemp
      exact ⟨∅, by simp, by simp⟩
    · obtain ⟨q₀, hq₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      have hslice : ∀ (i : Fin (p + 1)) (k : ℕ),
          ∃ M_ik : Finset (Fin p → ℕ),
            (M_ik : Set (Fin p → ℕ)) ⊆ Fin.removeNth i '' {q ∈ Q | q i = k} ∧
            ∀ u ∈ Fin.removeNth i '' {q ∈ Q | q i = k}, ∃ m ∈ M_ik, m ≤ u := fun i k ↦
        exists_finite_minimals_pi_nat p _
      choose M_ik hM_sub hM_le using hslice
      let lift : ∀ (i : Fin (p + 1)) (k : ℕ), (Fin p → ℕ) → (Fin (p + 1) → ℕ) :=
        fun i k u ↦ i.insertNth k u
      have hlift_mem : ∀ (i : Fin (p + 1)) (k : ℕ) {u : Fin p → ℕ},
          u ∈ Fin.removeNth i '' {q ∈ Q | q i = k} → lift i k u ∈ Q := by
        rintro i k _ ⟨q, ⟨hqQ, hqi⟩, rfl⟩
        have heq : lift i k (Fin.removeNth i q) = q := by
          ext j
          refine Fin.succAboveCases i ?_ ?_ j
          · simp [lift, hqi]
          · intro m
            simp [lift, Fin.removeNth_apply]
        rwa [heq]
      let M_all : Finset (Fin (p + 1) → ℕ) :=
        insert q₀ (Finset.univ.biUnion fun i : Fin (p + 1) ↦
          (Finset.range (q₀ i)).biUnion fun k ↦ (M_ik i k).image (lift i k))
      refine ⟨M_all, ?_, ?_⟩
      · intro x hx
        simp only [M_all, Finset.coe_insert, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ,
          Set.iUnion_true, Finset.mem_coe, Finset.mem_range, Finset.coe_image, Set.mem_insert_iff,
          Set.mem_iUnion, Set.mem_image] at hx
        rcases hx with rfl | ⟨i, k, _, u, huM, rfl⟩
        · exact hq₀
        · exact hlift_mem i k (hM_sub i k huM)
      · intro q hqQ
        by_cases hq₀_le : q₀ ≤ q
        · exact ⟨q₀, Finset.mem_insert_self _ _, hq₀_le⟩
        · rw [Pi.le_def] at hq₀_le
          push Not at hq₀_le
          obtain ⟨i, hi⟩ := hq₀_le
          have hu_mem : Fin.removeNth i q ∈ Fin.removeNth i '' {x ∈ Q | x i = q i} :=
            ⟨q, ⟨hqQ, rfl⟩, rfl⟩
          obtain ⟨m, hmM, hmu⟩ := hM_le i (q i) _ hu_mem
          refine ⟨lift i (q i) m, ?_, ?_⟩
          · simp only [M_all, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
              Finset.mem_range, Finset.mem_image, true_and]
            exact Or.inr ⟨i, q i, hi, m, hmM, rfl⟩
          · intro j
            refine Fin.succAboveCases i ?_ ?_ j
            · simp [lift]
            · intro r
              have hmr := hmu r
              simp only [Fin.removeNth_apply] at hmr
              simpa [lift] using hmr

variable {p : ℕ}

/-- The relation `x ≤_B y` (`y - x ∈ B`) on `Fin p → ℕ` induced by a subset `B ⊆ (Fin p → ℕ)`. -/
def LeRel (B : Set (Fin p → ℕ)) (x y : Fin p → ℕ) : Prop :=
  ∃ b ∈ B, x + b = y

/-- Definitional unfolding of `LeRel`. -/
lemma leRel_def (B : Set (Fin p → ℕ)) (x y : Fin p → ℕ) :
    LeRel B x y ↔ ∃ b ∈ B, x + b = y :=
  Iff.rfl

/-- `LeRel B` implies componentwise inequality `x ≤ y` in `Fin p → ℕ`. -/
theorem leRel_le {B : Set (Fin p → ℕ)} {x y : Fin p → ℕ} (h : LeRel B x y) : x ≤ y := by
  obtain ⟨b, _, rfl⟩ := h
  intro j
  exact Nat.le_add_right _ _

/-- For an additive submonoid `S`, `LeRel S` is reflexive. -/
theorem leRel_refl (S : AddSubmonoid (Fin p → ℕ)) (x : Fin p → ℕ) :
    LeRel (S : Set (Fin p → ℕ)) x x :=
  ⟨0, S.zero_mem, add_zero x⟩

/-- For an additive submonoid `S`, `LeRel S` is transitive. -/
theorem leRel_trans (S : AddSubmonoid (Fin p → ℕ)) {x y z : Fin p → ℕ}
    (hxy : LeRel (S : Set (Fin p → ℕ)) x y) (hyz : LeRel (S : Set (Fin p → ℕ)) y z) :
    LeRel (S : Set (Fin p → ℕ)) x z := by
  obtain ⟨s₁, hs₁, rfl⟩ := hxy
  obtain ⟨s₂, hs₂, rfl⟩ := hyz
  exact ⟨s₁ + s₂, S.add_mem hs₁ hs₂, (add_assoc x s₁ s₂).symm⟩

/-- `LeRel B` is antisymmetric for any `B`. -/
theorem leRel_antisymm {B : Set (Fin p → ℕ)} {x y : Fin p → ℕ}
    (hxy : LeRel B x y) (hyx : LeRel B y x) : x = y :=
  le_antisymm (leRel_le hxy) (leRel_le hyx)

end OrderAndDickson

/-! ### Ideals of Affine Semigroups and Ideal Minimal Generating Systems -/

section Ideals

variable {p : ℕ}

/-- A subset `P ⊆ S` of an additive submonoid `S ≤ (Fin p → ℕ)` is an ideal of `S` if
`P + S ⊆ P`. -/
def IsSemigroupIdeal (S : AddSubmonoid (Fin p → ℕ)) (P : Set (Fin p → ℕ)) : Prop :=
  P ⊆ (S : Set (Fin p → ℕ)) ∧ ∀ x ∈ P, ∀ s ∈ S, x + s ∈ P

/-- Definitional unfolding of `IsSemigroupIdeal`. -/
lemma isSemigroupIdeal_def (S : AddSubmonoid (Fin p → ℕ)) (P : Set (Fin p → ℕ)) :
    IsSemigroupIdeal S P ↔ P ⊆ (S : Set (Fin p → ℕ)) ∧ ∀ x ∈ P, ∀ s ∈ S, x + s ∈ P :=
  Iff.rfl

/-- An ideal `P` of `S` equals `S` if and only if `0 ∈ P`. -/
theorem isSemigroupIdeal_eq_self_iff_zero_mem {S : AddSubmonoid (Fin p → ℕ)}
    {P : Set (Fin p → ℕ)} (hP : IsSemigroupIdeal S P) :
    P = (S : Set (Fin p → ℕ)) ↔ (0 : Fin p → ℕ) ∈ P := by
  constructor
  · rintro rfl
    exact S.zero_mem
  · intro h0
    refine Set.Subset.antisymm hP.1 fun s hs ↦ ?_
    simpa using hP.2 0 h0 s hs

/-- For any ideal `P` of `S`, `P ∪ {0}` forms an additive submonoid of `Fin p → ℕ`. -/
def idealSubmonoid {S : AddSubmonoid (Fin p → ℕ)} (P : Set (Fin p → ℕ))
    (hP : IsSemigroupIdeal S P) : AddSubmonoid (Fin p → ℕ) where
  carrier := insert 0 P
  zero_mem' := Set.mem_insert 0 P
  add_mem' {a b} ha hb := by
    rw [Set.mem_insert_iff] at ha hb ⊢
    rcases ha with rfl | haP
    · simpa using hb
    · rcases hb with rfl | hbP
      · simpa using Or.inr haP
      · exact Or.inr (hP.2 a haP b (hP.1 hbP))

/-- Membership in `idealSubmonoid P hP`. -/
@[simp, grind =]
lemma mem_idealSubmonoid_iff {S : AddSubmonoid (Fin p → ℕ)} {P : Set (Fin p → ℕ)}
    (hP : IsSemigroupIdeal S P) {x : Fin p → ℕ} :
    x ∈ idealSubmonoid P hP ↔ x = 0 ∨ x ∈ P :=
  Iff.rfl

/-- Carrier set of `idealSubmonoid P hP`. -/
@[simp]
lemma coe_idealSubmonoid {S : AddSubmonoid (Fin p → ℕ)} {P : Set (Fin p → ℕ)}
    (hP : IsSemigroupIdeal S P) :
    (idealSubmonoid P hP : Set (Fin p → ℕ)) = insert 0 P :=
  rfl

/-- `idealSubmonoid P hP` is a submonoid of `S`. -/
theorem idealSubmonoid_le {S : AddSubmonoid (Fin p → ℕ)} {P : Set (Fin p → ℕ)}
    (hP : IsSemigroupIdeal S P) :
    idealSubmonoid P hP ≤ S := by
  intro x hx
  rcases hx with rfl | hxP
  · exact S.zero_mem
  · exact hP.1 hxP

/-- `coneOfSet (idealSubmonoid P hP : Set _)` equals `coneOfSet P`. -/
theorem coneOfSet_idealSubmonoid {S : AddSubmonoid (Fin p → ℕ)} {P : Set (Fin p → ℕ)}
    (hP : IsSemigroupIdeal S P) :
    coneOfSet (idealSubmonoid P hP : Set (Fin p → ℕ)) = coneOfSet P := by
  refine le_antisymm ?_ (coneOfSet_mono (Set.subset_insert 0 P))
  rw [coe_idealSubmonoid]
  have hsub : insert (0 : Fin p → ℕ) P ⊆ (coneOfSet P : Set (Fin p → ℕ)) := by
    rintro x (rfl | hxP)
    · exact (coneOfSet P).zero_mem
    · exact subset_coneOfSet P hxP
  have hmono := coneOfSet_mono hsub
  rwa [coneOfSet_coneOfSet] at hmono

/-- A subset `X ⊆ B` is `B`-incomparable if no two distinct elements `x, x' ∈ X` satisfy
`x' ≤_B x` (i.e. `x - x' ∉ B`). -/
def IsIncomparable (B X : Set (Fin p → ℕ)) : Prop :=
  X ⊆ B ∧ ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → ¬ LeRel B x' x

/-- Definitional unfolding of `IsIncomparable`. -/
lemma isIncomparable_def (B X : Set (Fin p → ℕ)) :
    IsIncomparable B X ↔ X ⊆ B ∧ ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → ¬ LeRel B x' x :=
  Iff.rfl

/-- The Minkowski sum `X + S = {x + s | x ∈ X, s ∈ S}` in `Fin p → ℕ`. -/
def idealAddSet (X S : Set (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  {y | ∃ x ∈ X, ∃ s ∈ S, x + s = y}

/-- Membership in `idealAddSet X S`. -/
@[simp, grind =]
lemma mem_idealAddSet_iff {X S : Set (Fin p → ℕ)} {y : Fin p → ℕ} :
    y ∈ idealAddSet X S ↔ ∃ x ∈ X, ∃ s ∈ S, x + s = y :=
  Iff.rfl

/-- If `X ⊆ S`, then `X + S` is an ideal of `S`. -/
theorem idealAddSet_isSemigroupIdeal {S : AddSubmonoid (Fin p → ℕ)} {X : Set (Fin p → ℕ)}
    (hX : X ⊆ (S : Set (Fin p → ℕ))) :
    IsSemigroupIdeal S (idealAddSet X (S : Set (Fin p → ℕ))) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, s, hs, rfl⟩
    exact S.add_mem (hX hx) hs
  · rintro _ ⟨x, hx, s₁, hs₁, rfl⟩ s₂ hs₂
    exact ⟨x, hx, s₁ + s₂, S.add_mem hs₁ hs₂, (add_assoc x s₁ s₂).symm⟩

/-- The set `Minimals_{\leq_B}(X)` of minimal elements of `X` with respect to `LeRel B`. -/
def minimalsLe (B X : Set (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  {x ∈ X | ∀ y ∈ X, LeRel B y x → y = x}

/-- Definitional unfolding of `minimalsLe`. -/
lemma minimalsLe_def (B X : Set (Fin p → ℕ)) :
    minimalsLe B X = {x ∈ X | ∀ y ∈ X, LeRel B y x → y = x} :=
  rfl

/-- Membership in `minimalsLe B X`. -/
@[simp, grind =]
lemma mem_minimalsLe_iff {B X : Set (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ minimalsLe B X ↔ x ∈ X ∧ ∀ y ∈ X, LeRel B y x → y = x :=
  Iff.rfl

/-- `minimalsLe B X` is `B`-incomparable whenever `X ⊆ B`. -/
theorem minimalsLe_isIncomparable {B X : Set (Fin p → ℕ)} (hX : X ⊆ B) :
    IsIncomparable B (minimalsLe B X) := by
  refine ⟨fun x hx ↦ hX hx.1, fun x hx x' hx' hne hle ↦ ?_⟩
  exact hne (hx.2 x' hx'.1 hle).symm

private lemma exists_finset_coeff_of_mem_closure {F : Finset (Fin p → ℕ)} {y : Fin p → ℕ}
    (hy : y ∈ AddSubmonoid.closure (F : Set (Fin p → ℕ))) :
    ∃ c : F → ℕ, ∑ f : F, c f • f.1 = y := by
  classical
  induction hy using AddSubmonoid.closure_induction with
  | mem g hg =>
    refine ⟨fun f ↦ if f = ⟨g, hg⟩ then 1 else 0, ?_⟩
    simp
  | zero =>
    exact ⟨0, by simp⟩
  | add a b _ _ iha ihb =>
    obtain ⟨ca, hca⟩ := iha
    obtain ⟨cb, hcb⟩ := ihb
    refine ⟨ca + cb, ?_⟩
    simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib, hca, hcb]

/-- Every `S`-incomparable subset of a finitely generated submonoid `S` is finite. -/
theorem finite_of_isIncomparable_subset_fg {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {X : Set (Fin p → ℕ)} (hX : IsIncomparable (S : Set (Fin p → ℕ)) X) :
    X.Finite := by
  classical
  obtain ⟨F, hF⟩ := AddSubmonoid.isAddFG_iff.mp hS
  have hex_coeff : ∀ x : X, ∃ c : F → ℕ, ∑ f : F, c f • f.1 = x.1 := fun x ↦
    exists_finset_coeff_of_mem_closure (hF.symm ▸ hX.1 x.2)
  let c_x : X → (F → ℕ) := fun x ↦ Classical.choose (hex_coeff x)
  have hc_x : ∀ x : X, ∑ f : F, c_x x f • f.1 = x.1 := fun x ↦ Classical.choose_spec (hex_coeff x)
  let e : (F → ℕ) ≃ (Fin (Fintype.card F) → ℕ) :=
    Equiv.piCongrLeft' (fun _ ↦ ℕ) (Fintype.equivFin F)
  let φ : X → (Fin (Fintype.card F) → ℕ) := fun x ↦ e (c_x x)
  have hφ_inj : Injective φ := by
    intro x y hxy
    have hceq : c_x x = c_x y := e.injective hxy
    apply Subtype.ext
    rw [← hc_x x, ← hc_x y, hceq]
  have hanti : ∀ u ∈ Set.range φ, ∀ v ∈ Set.range φ, u ≤ v → u = v := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ huv
    have hcle : c_x x ≤ c_x y := by
      intro f
      simpa [φ, e] using huv (Fintype.equivFin F f)
    let diff : Fin p → ℕ := ∑ f : F, (c_x y f - c_x x f) • f.1
    have hdiff_S : diff ∈ S := by
      rw [← hF]
      exact AddSubmonoid.sum_mem _ fun f _ ↦
        (AddSubmonoid.closure (F : Set (Fin p → ℕ))).nsmul_mem
          (AddSubmonoid.subset_closure f.2) _
    have hadd_eq : x.1 + diff = y.1 := by
      rw [← hc_x x, ← hc_x y]
      dsimp only [diff]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [← add_nsmul, Nat.add_sub_of_le (hcle f)]
    have hxy_eq : x.1 = y.1 := by
      by_contra hne
      exact hX.2 y.1 y.2 x.1 x.2 (Ne.symm hne) ⟨diff, hdiff_S, hadd_eq⟩
    rw [Subtype.ext hxy_eq]
  have hrange_fin : (Set.range φ).Finite := finite_antichain_pi_nat (Fintype.card F) _ hanti
  have : Finite (Set.range φ) := hrange_fin.to_subtype
  have : Finite X := Finite.of_injective (Set.rangeFactorization φ)
    (fun x y h ↦ hφ_inj (congrArg Subtype.val h))
  exact Set.toFinite X

/-- For any finitely generated submonoid `S` and `X ⊆ S`, `minimalsLe (S : Set _) X` is finite. -/
theorem finite_minimalsLe {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {X : Set (Fin p → ℕ)} (hX : X ⊆ (S : Set (Fin p → ℕ))) :
    (minimalsLe (S : Set (Fin p → ℕ)) X).Finite :=
  finite_of_isIncomparable_subset_fg hS (minimalsLe_isIncomparable hX)

/-- Every element of a subset `X ⊆ S` (`S.FG`) lies above some element of
`minimalsLe (S : Set _) X` in `≤_S`. -/
theorem exists_mem_minimalsLe_leRel {S : AddSubmonoid (Fin p → ℕ)} (_hS : S.FG)
    {X : Set (Fin p → ℕ)} (_hX : X ⊆ (S : Set (Fin p → ℕ))) {x : Fin p → ℕ} (hx : x ∈ X) :
    ∃ m ∈ minimalsLe (S : Set (Fin p → ℕ)) X, LeRel (S : Set (Fin p → ℕ)) m x := by
  classical
  have hfin_box : {y ∈ X | LeRel (S : Set (Fin p → ℕ)) y x}.Finite := by
    refine Set.Finite.subset (Set.Finite.pi fun j : Fin p ↦ Set.finite_Iic (x j)) ?_
    intro y hy j _
    exact leRel_le hy.2 j
  let box := hfin_box.toFinset
  have hbox_ne : box.Nonempty := ⟨x, hfin_box.mem_toFinset.mpr ⟨hx, leRel_refl S x⟩⟩
  let deg : (Fin p → ℕ) → ℕ := fun y ↦ ∑ j : Fin p, y j
  obtain ⟨m, hm_box, hm_min⟩ := box.exists_min_image deg hbox_ne
  rw [Set.Finite.mem_toFinset] at hm_box
  refine ⟨m, ⟨hm_box.1, fun y hyX hym ↦ ?_⟩, hm_box.2⟩
  have hy_box : y ∈ box :=
    hfin_box.mem_toFinset.mpr ⟨hyX, leRel_trans S hym hm_box.2⟩
  have hdeg_le : deg m ≤ deg y := hm_min y hy_box
  have hle_comp : y ≤ m := leRel_le hym
  ext j
  by_contra hne_j
  have hlt_j : y j < m j := lt_of_le_of_ne (hle_comp j) hne_j
  have hsum_lt : deg y < deg m :=
    Finset.sum_lt_sum (fun i _ ↦ hle_comp i) ⟨j, Finset.mem_univ j, hlt_j⟩
  omega

/-- For any ideal `P` of an affine semigroup `S`, `minimalsLe S P + S = P`. -/
theorem idealAddSet_minimalsLe_eq {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {P : Set (Fin p → ℕ)} (hP : IsSemigroupIdeal S P) :
    idealAddSet (minimalsLe (S : Set (Fin p → ℕ)) P) (S : Set (Fin p → ℕ)) = P := by
  ext y
  constructor
  · rintro ⟨m, hm, s, hs, rfl⟩
    exact hP.2 m hm.1 s hs
  · intro hyP
    obtain ⟨m, hm, s, hs, hms⟩ := exists_mem_minimalsLe_leRel hS hP.1 hyP
    exact ⟨m, hm, s, hs, hms⟩

/-- Uniqueness in Theorem 1: distinct `S`-incomparable subsets `X₁, X₂ ⊆ S` generate distinct
ideals `X₁ + S ≠ X₂ + S`. -/
theorem eq_of_isIncomparable_idealAddSet_eq {S : AddSubmonoid (Fin p → ℕ)}
    {X₁ X₂ : Set (Fin p → ℕ)}
    (hX₁ : IsIncomparable (S : Set (Fin p → ℕ)) X₁)
    (hX₂ : IsIncomparable (S : Set (Fin p → ℕ)) X₂)
    (heq : idealAddSet X₁ (S : Set (Fin p → ℕ)) = idealAddSet X₂ (S : Set (Fin p → ℕ))) :
    X₁ = X₂ := by
  have hsub : ∀ {A B : Set (Fin p → ℕ)},
      IsIncomparable (S : Set (Fin p → ℕ)) A →
      IsIncomparable (S : Set (Fin p → ℕ)) B →
      idealAddSet A (S : Set (Fin p → ℕ)) = idealAddSet B (S : Set (Fin p → ℕ)) →
      A ⊆ B := by
    intro A B hA hB hAB x hxA
    have hx_mem : x ∈ idealAddSet B (S : Set (Fin p → ℕ)) := by
      rw [← hAB]
      exact ⟨x, hxA, 0, S.zero_mem, add_zero x⟩
    obtain ⟨y, hyB, s₁, hs₁, hyx⟩ := hx_mem
    have hy_mem : y ∈ idealAddSet A (S : Set (Fin p → ℕ)) := by
      rw [hAB]
      exact ⟨y, hyB, 0, S.zero_mem, add_zero y⟩
    obtain ⟨x', hx'A, s₂, hs₂, hx'y⟩ := hy_mem
    have hx'x : x' = x := by
      by_contra hne
      exact hA.2 x hxA x' hx'A (Ne.symm hne)
        ⟨s₂ + s₁, S.add_mem hs₂ hs₁, by rw [← add_assoc, hx'y, hyx]⟩
    subst hx'x
    have hs_zero : s₂ + s₁ = 0 := by
      ext j
      have h := congrFun (by rw [← add_assoc, hx'y, hyx] : x' + (s₂ + s₁) = x') j
      simp only [Pi.add_apply, Pi.zero_apply] at h ⊢
      omega
    have hs₂_zero : s₂ = 0 := (add_eq_zero.mp hs_zero).1
    have hy_eq : y = x' := by simpa [hs₂_zero] using hx'y.symm
    exact hy_eq ▸ hyB
  exact Set.Subset.antisymm (hsub hX₁ hX₂ heq) (hsub hX₂ hX₁ heq.symm)

/-- **Theorem 1**: The ideals of an affine semigroup `S` are precisely the
sets `X + S` with `X` an `S`-incomparable subset of `S`, and distinct `S`-incomparable sets give
distinct ideals. -/
theorem thrIdealX_plus_S {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    (∀ P : Set (Fin p → ℕ), IsSemigroupIdeal S P ↔
      ∃ X : Set (Fin p → ℕ), IsIncomparable (S : Set (Fin p → ℕ)) X ∧
        idealAddSet X (S : Set (Fin p → ℕ)) = P) ∧
    (∀ X₁ X₂ : Set (Fin p → ℕ),
      IsIncomparable (S : Set (Fin p → ℕ)) X₁ →
      IsIncomparable (S : Set (Fin p → ℕ)) X₂ →
      idealAddSet X₁ (S : Set (Fin p → ℕ)) = idealAddSet X₂ (S : Set (Fin p → ℕ)) →
      X₁ = X₂) := by
  refine ⟨fun P ↦ ⟨fun hP ↦ ⟨minimalsLe (S : Set (Fin p → ℕ)) P,
    minimalsLe_isIncomparable hP.1, idealAddSet_minimalsLe_eq hS hP⟩, ?_⟩,
    fun X₁ X₂ h₁ h₂ heq ↦ eq_of_isIncomparable_idealAddSet_eq h₁ h₂ heq⟩
  rintro ⟨X, hX, rfl⟩
  exact idealAddSet_isSemigroupIdeal hX.1

/-- The ideal minimal system of generators `imsg_S(P)` of an ideal `P` of `S`. -/
def imsg (S : AddSubmonoid (Fin p → ℕ)) (P : Set (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  minimalsLe (S : Set (Fin p → ℕ)) P

/-- **Lemma 2**: For any ideal `P` of an affine semigroup `S`, `imsg_S(P)` equals
`Minimals_{\leq_S}(P)`, is `S`-incomparable and finite, and is the unique `S`-incomparable
generating set of `P`. -/
theorem imsg_eq_minimalsLe (S : AddSubmonoid (Fin p → ℕ)) (P : Set (Fin p → ℕ)) :
    imsg S P = minimalsLe (S : Set (Fin p → ℕ)) P :=
  rfl

/-- `imsg S P` is the unique `S`-incomparable subset `X` with `X + S = P`. -/
theorem imsg_unique_spec {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {P : Set (Fin p → ℕ)} (hP : IsSemigroupIdeal S P) :
    IsIncomparable (S : Set (Fin p → ℕ)) (imsg S P) ∧
      (imsg S P).Finite ∧
      idealAddSet (imsg S P) (S : Set (Fin p → ℕ)) = P ∧
      ∀ X : Set (Fin p → ℕ), IsIncomparable (S : Set (Fin p → ℕ)) X →
        idealAddSet X (S : Set (Fin p → ℕ)) = P → X = imsg S P := by
  refine ⟨minimalsLe_isIncomparable hP.1, finite_minimalsLe hS hP.1,
    idealAddSet_minimalsLe_eq hS hP, fun X hX hXP ↦ ?_⟩
  exact eq_of_isIncomparable_idealAddSet_eq hX (minimalsLe_isIncomparable hP.1)
    (hXP.trans (idealAddSet_minimalsLe_eq hS hP).symm)

/-! ### Affine and `𝒞`-Semigroup Ideals (Lemmas 3–5, Proposition 6) -/

/-- **Lemma 3**: Given an affine semigroup `S` and an ideal `P` of `S`,
`P ∪ {0}` is an affine semigroup if and only if `𝒞_P` is finitely generated (an affine cone). -/
theorem isAffineSemigroup_idealSubmonoid_iff {S : AddSubmonoid (Fin p → ℕ)}
    {P : Set (Fin p → ℕ)} (hP : IsSemigroupIdeal S P) :
    IsAffineSemigroup (idealSubmonoid P hP) ↔ (coneOfSet P).FG := by
  classical
  constructor
  · intro hT
    have hcone := coneOfSet_fg_of_fg hT
    rwa [coneOfSet_idealSubmonoid] at hcone
  · intro hcone
    obtain ⟨G, hG⟩ := AddSubmonoid.isAddFG_iff.mp hcone
    have hex_k : ∀ g : G, ∃ k : ℕ, 0 < k ∧ k • g.1 ∈ idealSubmonoid P hP := by
      intro g
      have hg_cone : g.1 ∈ coneOfSet P := by
        rw [← hG]
        exact AddSubmonoid.subset_closure g.2
      obtain ⟨k, hkpos, hkcl⟩ := (mem_coneOfSet_iff_exists_nsmul_mem_closure P g.1).mp hg_cone
      have hcl_le : AddSubmonoid.closure P ≤ idealSubmonoid P hP :=
        AddSubmonoid.closure_le.mpr (Set.subset_insert 0 P)
      exact ⟨k, hkpos, hcl_le hkcl⟩
    let k_g : G → ℕ := fun g ↦ Classical.choose (hex_k g)
    have hk_g : ∀ g : G, 0 < k_g g ∧ k_g g • g.1 ∈ idealSubmonoid P hP :=
      fun g ↦ Classical.choose_spec (hex_k g)
    let R_box : Finset (G → ℕ) := Fintype.piFinset fun g : G ↦ Finset.range (k_g g)
    let remVec : (G → ℕ) → (Fin p → ℕ) := fun r ↦ ∑ g : G, r g • g.1
    let Q_r : (G → ℕ) → Set (G → ℕ) := fun r ↦
      {q : G → ℕ | (∑ g : G, q g • (k_g g • g.1)) + remVec r ∈ idealSubmonoid P hP}
    let eG : (G → ℕ) ≃ (Fin (Fintype.card G) → ℕ) :=
      Equiv.piCongrLeft' (fun _ ↦ ℕ) (Fintype.equivFin G)
    have hmin_Q : ∀ r : G → ℕ, ∃ M_r : Finset (G → ℕ),
        (M_r : Set (G → ℕ)) ⊆ Q_r r ∧ ∀ q ∈ Q_r r, ∃ m ∈ M_r, m ≤ q := by
      intro r
      obtain ⟨M', hM'_sub, hM'_le⟩ :=
        exists_finite_minimals_pi_nat (Fintype.card G) (eG '' Q_r r)
      refine ⟨M'.image eG.symm, ?_, ?_⟩
      · rw [Finset.coe_image]
        rintro _ ⟨v, hvM, rfl⟩
        obtain ⟨q, hqQ, hqv⟩ := hM'_sub hvM
        have hq_eq : eG.symm v = q := by rw [← hqv]; exact eG.symm_apply_apply q
        rwa [hq_eq]
      · intro q hqQ
        obtain ⟨v, hvM, hv_le⟩ := hM'_le (eG q) ⟨q, hqQ, rfl⟩
        refine ⟨eG.symm v, Finset.mem_image_of_mem _ hvM, fun g ↦ ?_⟩
        simpa [eG] using hv_le (Fintype.equivFin G g)
    let M_r : (G → ℕ) → Finset (G → ℕ) := fun r ↦ Classical.choose (hmin_Q r)
    have hM_r : ∀ r : G → ℕ,
        (M_r r : Set (G → ℕ)) ⊆ Q_r r ∧ ∀ q ∈ Q_r r, ∃ m ∈ M_r r, m ≤ q :=
      fun r ↦ Classical.choose_spec (hmin_Q r)
    let genRay : Finset (Fin p → ℕ) := Finset.univ.image fun g : G ↦ k_g g • g.1
    let genShift : Finset (Fin p → ℕ) :=
      R_box.biUnion fun r ↦ (M_r r).image fun q ↦
        (∑ g : G, q g • (k_g g • g.1)) + remVec r
    refine AddSubmonoid.isAddFG_iff.mpr ⟨genRay ∪ genShift, le_antisymm ?_ ?_⟩
    · rw [AddSubmonoid.closure_le]
      intro y hy
      rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe] at hy
      rcases hy with hyRay | hyShift
      · rw [Finset.mem_image] at hyRay
        obtain ⟨g, -, rfl⟩ := hyRay
        exact (hk_g g).2
      · rw [Finset.mem_biUnion] at hyShift
        obtain ⟨r, -, hq_img⟩ := hyShift
        rw [Finset.mem_image] at hq_img
        obtain ⟨q, hqM, rfl⟩ := hq_img
        exact (hM_r r).1 hqM
    · intro x hxT
      have hx_cone : x ∈ coneOfSet P := by
        rw [← coneOfSet_idealSubmonoid hP]
        exact subset_coneOfSet _ hxT
      rw [← hG] at hx_cone
      have hex_c : ∀ z ∈ AddSubmonoid.closure (G : Set (Fin p → ℕ)),
          ∃ c : G → ℕ, ∑ g : G, c g • g.1 = z := by
        intro z hz
        induction hz using AddSubmonoid.closure_induction with
        | mem g hg =>
          refine ⟨fun f ↦ if f = ⟨g, hg⟩ then 1 else 0, ?_⟩
          simp
        | zero => exact ⟨0, by simp⟩
        | add a b _ _ iha ihb =>
          obtain ⟨ca, hca⟩ := iha
          obtain ⟨cb, hcb⟩ := ihb
          exact ⟨ca + cb, by simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib, hca, hcb]⟩
      obtain ⟨c, hcx⟩ := hex_c x hx_cone
      let q : G → ℕ := fun g ↦ c g / k_g g
      let r : G → ℕ := fun g ↦ c g % k_g g
      have hr_mem : r ∈ R_box := by
        rw [Fintype.mem_piFinset]
        intro g
        exact Finset.mem_range.mpr (Nat.mod_lt (c g) (hk_g g).1)
      have hx_decomp : (∑ g : G, q g • (k_g g • g.1)) + remVec r = x := by
        rw [← hcx]
        dsimp only [remVec]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [← mul_nsmul', ← add_nsmul, mul_comm (q g) (k_g g), Nat.div_add_mod]
      have hqQ : q ∈ Q_r r := by
        change (∑ g : G, q g • (k_g g • g.1)) + remVec r ∈ idealSubmonoid P hP
        rwa [hx_decomp]
      obtain ⟨q₀, hq₀M, hq₀_le⟩ := (hM_r r).2 q hqQ
      let base : Fin p → ℕ := (∑ g : G, q₀ g • (k_g g • g.1)) + remVec r
      have hbase_mem : base ∈ AddSubmonoid.closure ((genRay ∪ genShift : Finset _) : Set _) := by
        refine AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_right _ ?_))
        rw [Finset.mem_biUnion]
        exact ⟨r, hr_mem, Finset.mem_image_of_mem _ hq₀M⟩
      have htail_mem : (∑ g : G, (q g - q₀ g) • (k_g g • g.1)) ∈
          AddSubmonoid.closure ((genRay ∪ genShift : Finset _) : Set _) := by
        refine AddSubmonoid.sum_mem _ fun g _ ↦ ?_
        refine (AddSubmonoid.closure _).nsmul_mem ?_ _
        refine AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left _ ?_))
        exact Finset.mem_image_of_mem _ (Finset.mem_univ g)
      have hx_split : base + ∑ g : G, (q g - q₀ g) • (k_g g • g.1) = x := by
        rw [← hx_decomp]
        dsimp only [base]
        rw [add_right_comm, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [← add_nsmul, Nat.add_sub_of_le (hq₀_le g)]
      rw [← hx_split]
      exact (AddSubmonoid.closure _).add_mem hbase_mem htail_mem

/-- **Lemma 4**: Given an affine semigroup `S` and an ideal `P` of `S`,
`P ∪ {0}` is an affine semigroup and `𝒞_P = 𝒞_S` if and only if `P \ {0}` meets every extremal
ray of `𝒞_S`. -/
theorem isAffineSemigroup_and_coneOfSet_eq_iff {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsAffineSemigroup S) {P : Set (Fin p → ℕ)} (hP : IsSemigroupIdeal S P) :
    (IsAffineSemigroup (idealSubmonoid P hP) ∧
      coneOfSet P = coneOfSet (S : Set (Fin p → ℕ))) ↔
    ∀ τ : ExtremalRay S, ((P \ {0}) ∩ extremalRaySet τ).Nonempty := by
  constructor
  · rintro ⟨_, hcone_eq⟩ τ
    obtain ⟨x, hxτ, hxS, hx0⟩ := exists_mem_extremalRaySet_inter_ne_zero τ
    have hx_coneP : x ∈ coneOfSet P := by
      rw [hcone_eq]
      exact closure_le_coneOfSet _ (AddSubmonoid.subset_closure hxS)
    obtain ⟨k, hkpos, hkx_cl⟩ := (mem_coneOfSet_iff_exists_nsmul_mem_closure P x).mp hx_coneP
    have hcl_le : AddSubmonoid.closure P ≤ idealSubmonoid P hP :=
      AddSubmonoid.closure_le.mpr (Set.subset_insert 0 P)
    have hkx_T := hcl_le hkx_cl
    have hkx_ne : k • x ≠ 0 := fun h ↦ hx0 (nsmul_right_injective hkpos.ne' (by simpa using h))
    have hkx_P : k • x ∈ P \ {0} := by
      rcases hkx_T with h0 | hmem
      · exact (hkx_ne h0).elim
      · exact ⟨hmem, Set.mem_singleton_iff.not.mpr hkx_ne⟩
    obtain ⟨z, hzτ, rfl⟩ := hxτ
    exact ⟨k • z.1, hkx_P, ⟨k • z, τ.1.toAddSubmonoid.nsmul_mem hzτ k, rfl⟩⟩
  · intro hmeet
    have hcone_eq : coneOfSet P = coneOfSet (S : Set (Fin p → ℕ)) := by
      refine le_antisymm (coneOfSet_mono hP.1) ?_
      rw [coneOfSet_eq_coneOfSet_extremalRays hS]
      have hsub : (⋃ τ : ExtremalRay S, extremalRaySet τ) ⊆
          (coneOfSet P : Set (Fin p → ℕ)) := by
        rintro _ ⟨_, ⟨τ, rfl⟩, hxτ⟩
        obtain ⟨y, ⟨hyP, hy0⟩, hyτ⟩ := hmeet τ
        obtain ⟨e, heτ, _, he_span⟩ := exists_primitive_generator_extremalRay hS τ
        obtain ⟨k, rfl⟩ := he_span y hyτ
        have hkpos : 0 < k := by
          by_contra h0
          rw [Nat.not_lt, Nat.le_zero] at h0
          subst h0
          simp at hy0
        have he_coneP : e ∈ coneOfSet P :=
          (nsmul_mem_coneOfSet_iff P hkpos e).mp (subset_coneOfSet P hyP)
        obtain ⟨m, rfl⟩ := he_span _ hxτ
        exact (coneOfSet P).nsmul_mem he_coneP m
      have hmono := coneOfSet_mono hsub
      rwa [coneOfSet_coneOfSet] at hmono
    refine ⟨(isAffineSemigroup_idealSubmonoid_iff hP).mpr ?_, hcone_eq⟩
    rw [hcone_eq]
    exact coneOfSet_fg_of_fg hS

private lemma nsmul_left_injective_pi_nat {τ : Fin p → ℕ} (hτ : τ ≠ 0) {a b : ℕ}
    (h : a • τ = b • τ) : a = b := by
  have hex : ∃ j, τ j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hτ (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hmul : a * τ j = b * τ j := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun h j
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hj) hmul

/-- **Lemma 5**: Let `S` be a `𝒞`-semigroup and `P` a non-empty ideal of
`S`. If `P ∪ {0}` is a `𝒞`-semigroup, then `𝒞_P = 𝒞_S`. -/
theorem coneOfSet_eq_of_isCSemigroup_idealSubmonoid {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup S) {P : Set (Fin p → ℕ)} (hP : IsSemigroupIdeal S P)
    (hP_ne : P.Nonempty) (hT : IsCSemigroup (idealSubmonoid P hP)) :
    coneOfSet P = coneOfSet (S : Set (Fin p → ℕ)) := by
  refine le_antisymm (coneOfSet_mono hP.1) ?_
  intro τ hτS
  by_contra hτP
  have hτ_ne : τ ≠ 0 := fun h0 ↦ hτP (h0 ▸ (coneOfSet P).zero_mem)
  obtain ⟨x, hxP⟩ := hP_ne
  have hinf_S : {k : ℕ | k • τ ∈ S}.Infinite := by
    have hinj : Injective (fun k : ℕ ↦ k • τ) :=
      fun _ _ hab ↦ nsmul_left_injective_pi_nat hτ_ne hab
    have hrange_inf : (Set.range (fun k : ℕ ↦ k • τ)).Infinite :=
      Set.infinite_range_of_injective hinj
    have hdiff_inf : (Set.range (fun k : ℕ ↦ k • τ) \ gapSet S).Infinite :=
      hrange_inf.sdiff hS.2
    refine Set.Infinite.mono ?_ (hdiff_inf.preimage Set.sdiff_subset)
    rintro k ⟨⟨m, hmk⟩, hnot_gap⟩
    have hm_eq : m = k := hinj hmk
    subst hm_eq
    by_contra hmS
    exact hnot_gap ⟨(coneOfSet (S : Set (Fin p → ℕ))).nsmul_mem hτS m, hmS⟩
  have hconeP_fg : (coneOfSet P).FG := (isAffineSemigroup_idealSubmonoid_iff hP).mp hT.1
  obtain ⟨A, hA⟩ := AddSubmonoid.isAddFG_iff.mp hconeP_fg
  have hex_k : ∀ k ∈ {k : ℕ | k • τ ∈ S}, ∃ coeff : A → ℕ, ∑ a : A, coeff a • a.1 = x + k • τ := by
    intro k hkS
    have hxk_P : x + k • τ ∈ P := hP.2 x hxP (k • τ) hkS
    exact exists_finset_coeff_of_mem_closure (hA.symm ▸ subset_coneOfSet P hxk_P)
  let coeff_k : {k : ℕ // k • τ ∈ S} → (A → ℕ) := fun k ↦ Classical.choose (hex_k k.1 k.2)
  have hcoeff_k : ∀ k : {k : ℕ // k • τ ∈ S}, ∑ a : A, coeff_k k a • a.1 = x + k.1 • τ :=
    fun k ↦ Classical.choose_spec (hex_k k.1 k.2)
  have : Infinite {k : ℕ // k • τ ∈ S} := hinf_S.to_subtype
  have hcoeff_inj : Injective coeff_k := by
    intro k₁ k₂ h12
    have hsum1 := hcoeff_k k₁
    rw [h12, hcoeff_k k₂] at hsum1
    have hnsmul : k₁.1 • τ = k₂.1 • τ := add_left_cancel hsum1.symm
    exact Subtype.ext (nsmul_left_injective_pi_nat hτ_ne hnsmul)
  let eA : (A → ℕ) ≃ (Fin (Fintype.card A) → ℕ) :=
    Equiv.piCongrLeft' (fun _ ↦ ℕ) (Fintype.equivFin A)
  have hnot_anti : ¬ ∀ u ∈ Set.range (eA ∘ coeff_k), ∀ v ∈ Set.range (eA ∘ coeff_k),
      u ≤ v → u = v := by
    intro hanti
    have hfin := finite_antichain_pi_nat (Fintype.card A) _ hanti
    have : Finite (Set.range (eA ∘ coeff_k)) := hfin.to_subtype
    have : Finite {k : ℕ // k • τ ∈ S} :=
      Finite.of_injective (Set.rangeFactorization (eA ∘ coeff_k))
        (fun a b h ↦ (eA.injective.comp hcoeff_inj) (congrArg Subtype.val h))
    exact not_finite {k : ℕ // k • τ ∈ S}
  push Not at hnot_anti
  obtain ⟨_, ⟨k₁, rfl⟩, _, ⟨k₂, rfl⟩, hle12, hne12⟩ := hnot_anti
  have hk_ne : k₁ ≠ k₂ := fun h ↦ hne12 (by simp [h])
  have hcle : coeff_k k₁ ≤ coeff_k k₂ := by
    intro a
    simpa [eA] using hle12 (Fintype.equivFin A a)
  have hk_lt : k₁.1 < k₂.1 := by
    by_contra hk_ge
    push Not at hk_ge
    have hsum_le : x + k₂.1 • τ ≤ x + k₁.1 • τ := by
      intro j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right (τ j) hk_ge) (x j)
    have hsum_ge : x + k₁.1 • τ ≤ x + k₂.1 • τ := by
      rw [← hcoeff_k k₁, ← hcoeff_k k₂]
      intro j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_le_sum fun a _ ↦ Nat.mul_le_mul_right (a.1 j) (hcle a)
    have heq_vec : x + k₁.1 • τ = x + k₂.1 • τ := le_antisymm hsum_ge hsum_le
    exact hk_ne (Subtype.ext (nsmul_left_injective_pi_nat hτ_ne (add_left_cancel heq_vec)))
  have hdiff_coneP : (k₂.1 - k₁.1) • τ ∈ coneOfSet P := by
    rw [← hA]
    have heq_sum : (k₂.1 - k₁.1) • τ = ∑ a : A, (coeff_k k₂ a - coeff_k k₁ a) • a.1 := by
      ext j
      have h1 := congrFun (hcoeff_k k₁) j
      have h2 := congrFun (hcoeff_k k₂) j
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      have hsum_sub : (∑ a : A, (coeff_k k₂ a - coeff_k k₁ a) * a.1 j) +
          ∑ a : A, coeff_k k₁ a * a.1 j = ∑ a : A, coeff_k k₂ a * a.1 j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Nat.add_mul, Nat.sub_add_cancel (hcle a)]
      rw [Nat.sub_mul]
      omega
    rw [heq_sum]
    exact AddSubmonoid.sum_mem _ fun a _ ↦
      (AddSubmonoid.closure (A : Set (Fin p → ℕ))).nsmul_mem (AddSubmonoid.subset_closure a.2) _
  exact hτP ((nsmul_mem_coneOfSet_iff P (Nat.sub_pos_of_lt hk_lt) τ).mp hdiff_coneP)

/-- **Proposition 6**: Let `S` be a `𝒞`-semigroup and `P` a non-empty
ideal of `S`. Then `P ∪ {0}` is a `𝒞`-semigroup if and only if there exists a finite set
`Y ⊆ P \ {0}` meeting every extremal ray of `𝒞_S`. -/
theorem isCSemigroup_idealSubmonoid_iff {S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup S) {P : Set (Fin p → ℕ)} (hP : IsSemigroupIdeal S P)
    (hP_ne : P.Nonempty) :
    IsCSemigroup (idealSubmonoid P hP) ↔
      ∃ Y : Finset (Fin p → ℕ), (Y : Set (Fin p → ℕ)) ⊆ P \ {0} ∧
        ∀ τ : ExtremalRay S, ((Y : Set (Fin p → ℕ)) ∩ extremalRaySet τ).Nonempty := by
  classical
  have : Finite (ExtremalRay S) := finite_extremalRay hS.1
  have : Fintype (ExtremalRay S) := Fintype.ofFinite (ExtremalRay S)
  constructor
  · intro hT
    have hcone_eq := coneOfSet_eq_of_isCSemigroup_idealSubmonoid hS hP hP_ne hT
    have hmeet := (isAffineSemigroup_and_coneOfSet_eq_iff hS.1 hP).mp ⟨hT.1, hcone_eq⟩
    let y_τ : ExtremalRay S → (Fin p → ℕ) := fun τ ↦ Classical.choose (hmeet τ)
    have hy_τ : ∀ τ : ExtremalRay S, y_τ τ ∈ (P \ {0}) ∩ extremalRaySet τ :=
      fun τ ↦ Classical.choose_spec (hmeet τ)
    refine ⟨Finset.univ.image y_τ, ?_, ?_⟩
    · rw [Finset.coe_image]
      rintro _ ⟨τ, -, rfl⟩
      exact (hy_τ τ).1
    · intro τ
      exact ⟨y_τ τ, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ τ)),
        (hy_τ τ).2⟩
  · rintro ⟨Y, hYP, hY_meet⟩
    have hP_meet : ∀ τ : ExtremalRay S, ((P \ {0}) ∩ extremalRaySet τ).Nonempty := by
      intro τ
      obtain ⟨y, hyY, hyτ⟩ := hY_meet τ
      exact ⟨y, hYP hyY, hyτ⟩
    obtain ⟨hT_aff, hcone_eq⟩ := (isAffineSemigroup_and_coneOfSet_eq_iff hS.1 hP).mpr hP_meet
    refine ⟨hT_aff, ?_⟩
    have hconeY_eq : coneOfSet (Y : Set (Fin p → ℕ)) = coneOfSet (S : Set (Fin p → ℕ)) := by
      have hY_ideal := idealAddSet_isSemigroupIdeal
        (Set.Subset.trans hYP (Set.Subset.trans Set.sdiff_subset hP.1))
      have hY_cone_sub : coneOfSet (idealAddSet (Y : Set (Fin p → ℕ)) (S : Set (Fin p → ℕ))) =
          coneOfSet (Y : Set (Fin p → ℕ)) := by
        refine le_antisymm ?_ (coneOfSet_mono fun y hy ↦ ⟨y, hy, 0, S.zero_mem, add_zero y⟩)
        have hsub : idealAddSet (Y : Set (Fin p → ℕ)) (S : Set (Fin p → ℕ)) ⊆
            (coneOfSet (Y : Set (Fin p → ℕ)) : Set (Fin p → ℕ)) := by
          rintro _ ⟨y, hyY, s, hsS, rfl⟩
          have hs_coneY : s ∈ coneOfSet (Y : Set (Fin p → ℕ)) := by
            have hle : coneOfSet (S : Set (Fin p → ℕ)) ≤ coneOfSet (Y : Set (Fin p → ℕ)) := by
              rw [coneOfSet_eq_coneOfSet_extremalRays hS.1]
              have hsub_ray : (⋃ τ : ExtremalRay S, extremalRaySet τ) ⊆
                  (coneOfSet (Y : Set (Fin p → ℕ)) : Set (Fin p → ℕ)) := by
                rintro _ ⟨_, ⟨τ, rfl⟩, hxτ⟩
                obtain ⟨y₀, hy₀Y, hy₀τ⟩ := hY_meet τ
                obtain ⟨e, heτ, _, he_span⟩ := exists_primitive_generator_extremalRay hS.1 τ
                obtain ⟨k, rfl⟩ := he_span y₀ hy₀τ
                have hkpos : 0 < k := by
                  by_contra h0
                  rw [Nat.not_lt, Nat.le_zero] at h0
                  subst h0
                  exact (hYP hy₀Y).2 (by simp)
                have he_coneY : e ∈ coneOfSet (Y : Set (Fin p → ℕ)) :=
                  (nsmul_mem_coneOfSet_iff (Y : Set (Fin p → ℕ)) hkpos e).mp
                    (subset_coneOfSet _ hy₀Y)
                obtain ⟨m, rfl⟩ := he_span _ hxτ
                exact (coneOfSet (Y : Set (Fin p → ℕ))).nsmul_mem he_coneY m
              have hmono := coneOfSet_mono hsub_ray
              rwa [coneOfSet_coneOfSet] at hmono
            exact hle (closure_le_coneOfSet _ (AddSubmonoid.subset_closure hsS))
          exact (coneOfSet (Y : Set (Fin p → ℕ))).add_mem (subset_coneOfSet _ hyY) hs_coneY
        have hmono := coneOfSet_mono hsub
        rwa [coneOfSet_coneOfSet] at hmono
      rw [← hY_cone_sub]
      refine ((isAffineSemigroup_and_coneOfSet_eq_iff hS.1 hY_ideal).mpr ?_).2
      intro τ
      obtain ⟨y, hyY, hyτ⟩ := hY_meet τ
      exact ⟨y, ⟨⟨y, hyY, 0, S.zero_mem, add_zero y⟩, (hYP hyY).2⟩, hyτ⟩
    obtain ⟨B, hB⟩ := AddSubmonoid.isAddFG_iff.mp (coneOfSet_fg_of_fg hS.1)
    have hex_kb : ∀ b : B,
        ∃ k : ℕ, 0 < k ∧ k • b.1 ∈ AddSubmonoid.closure (Y : Set (Fin p → ℕ)) := by
      intro b
      have hb_coneY : b.1 ∈ coneOfSet (Y : Set (Fin p → ℕ)) := by
        rw [hconeY_eq, ← hB]
        exact AddSubmonoid.subset_closure b.2
      exact (mem_coneOfSet_iff_exists_nsmul_mem_closure (Y : Set (Fin p → ℕ)) b.1).mp hb_coneY
    let k_b : B → ℕ := fun b ↦ Classical.choose (hex_kb b)
    have hk_b : ∀ b : B, 0 < k_b b ∧ k_b b • b.1 ∈ AddSubmonoid.closure (Y : Set (Fin p → ℕ)) :=
      fun b ↦ Classical.choose_spec (hex_kb b)
    let boxB : Finset (B → ℕ) := Fintype.piFinset fun b : B ↦ Finset.range (k_b b)
    let finShell : Set (Fin p → ℕ) :=
      ((boxB.image fun c : B → ℕ ↦ ∑ b : B, c b • b.1) : Set (Fin p → ℕ)) ∪
        {z | ∃ y ∈ Y, ∃ h ∈ gapSet S, y + h = z}
    have hfinShell : finShell.Finite := by
      refine Set.Finite.union (Finset.finite_toSet _) ?_
      have hprod : ((Y : Set (Fin p → ℕ)) ×ˢ gapSet S).Finite :=
        (Finset.finite_toSet Y).prod hS.2
      refine Set.Finite.subset (hprod.image fun q : (Fin p → ℕ) × (Fin p → ℕ) ↦ q.1 + q.2) ?_
      rintro _ ⟨y, hyY, h, hh, rfl⟩
      exact ⟨(y, h), ⟨hyY, hh⟩, rfl⟩
    refine hfinShell.subset ?_
    intro z hz_gap
    have hz_coneS : z ∈ coneOfSet (S : Set (Fin p → ℕ)) := by
      rw [← hcone_eq, ← coneOfSet_idealSubmonoid hP]
      exact hz_gap.1
    rw [← hB] at hz_coneS
    have hex_c : ∀ u ∈ AddSubmonoid.closure (B : Set (Fin p → ℕ)),
        ∃ c : B → ℕ, ∑ b : B, c b • b.1 = u := by
      intro u hu
      induction hu using AddSubmonoid.closure_induction with
      | mem b hb =>
        refine ⟨fun f ↦ if f = ⟨b, hb⟩ then 1 else 0, ?_⟩
        simp
      | zero => exact ⟨0, by simp⟩
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        obtain ⟨c₁, hc₁⟩ := ih₁
        obtain ⟨c₂, hc₂⟩ := ih₂
        exact ⟨c₁ + c₂, by simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib, hc₁, hc₂]⟩
    obtain ⟨c, hcz⟩ := hex_c z hz_coneS
    let c' : B → ℕ := fun b ↦ if b.1 = 0 then 0 else c b
    have hc'z : ∑ b : B, c' b • b.1 = z := by
      rw [← hcz]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [c']
      split_ifs with hb0
      · simp [hb0]
      · rfl
    by_cases hsmall : ∀ b : B, c' b < k_b b
    · left
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨c', (Fintype.mem_piFinset).mpr fun b ↦ Finset.mem_range.mpr (hsmall b), hc'z⟩
    · right
      push Not at hsmall
      obtain ⟨b₀, hb₀⟩ := hsmall
      have hb₀_ne0 : b₀.1 ≠ 0 := by
        intro h0
        have hc'0 : c' b₀ = 0 := by simp [c', h0]
        have hkpos := (hk_b b₀).1
        omega
      have hkb₀_ne : k_b b₀ • b₀.1 ≠ 0 :=
        fun h0 ↦ hb₀_ne0 (nsmul_right_injective (hk_b b₀).1.ne' (by simpa using h0))
      have hex_y : ∀ u ∈ AddSubmonoid.closure (Y : Set (Fin p → ℕ)),
          u ≠ 0 → ∃ y ∈ Y, ∃ w ∈ S, y + w = u := by
        intro u hu
        induction hu using AddSubmonoid.closure_induction with
        | mem y hyY =>
          intro _
          exact ⟨y, hyY, 0, S.zero_mem, add_zero y⟩
        | zero =>
          intro h0
          exact (h0 rfl).elim
        | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
          intro hne
          by_cases hu₁0 : u₁ = 0
          · subst hu₁0
            simpa using ih₂ (by simpa using hne)
          · obtain ⟨y, hyY, w, hwS, hyw⟩ := ih₁ hu₁0
            have hu₂S : u₂ ∈ S := by
              have hclS : AddSubmonoid.closure (Y : Set (Fin p → ℕ)) ≤ S :=
                AddSubmonoid.closure_le.mpr
                  (Set.Subset.trans hYP (Set.Subset.trans Set.sdiff_subset hP.1))
              exact hclS hu₂
            exact ⟨y, hyY, w + u₂, S.add_mem hwS hu₂S, by rw [← add_assoc, hyw]⟩
      obtain ⟨y, hyY, w, hwS, hyw⟩ := hex_y (k_b b₀ • b₀.1) (hk_b b₀).2 hkb₀_ne
      let rem : Fin p → ℕ :=
        (c' b₀ - k_b b₀) • b₀.1 + ∑ b ∈ Finset.univ.erase b₀, c' b • b.1
      have hrem_coneS : rem ∈ coneOfSet (S : Set (Fin p → ℕ)) := by
        rw [← hB]
        refine (AddSubmonoid.closure _).add_mem
          ((AddSubmonoid.closure _).nsmul_mem (AddSubmonoid.subset_closure b₀.2) _) ?_
        exact AddSubmonoid.sum_mem _ fun b _ ↦
          (AddSubmonoid.closure _).nsmul_mem (AddSubmonoid.subset_closure b.2) _
      have hz_split : y + (w + rem) = z := by
        calc
          y + (w + rem) = (y + w) + rem := (add_assoc y w rem).symm
          _ = k_b b₀ • b₀.1 + ((c' b₀ - k_b b₀) • b₀.1 +
                ∑ b ∈ Finset.univ.erase b₀, c' b • b.1) := by rw [hyw]
          _ = (k_b b₀ • b₀.1 + (c' b₀ - k_b b₀) • b₀.1) +
                ∑ b ∈ Finset.univ.erase b₀, c' b • b.1 :=
              (add_assoc _ _ _).symm
          _ = c' b₀ • b₀.1 + ∑ b ∈ Finset.univ.erase b₀, c' b • b.1 := by
              rw [← add_nsmul, Nat.add_sub_of_le hb₀]
          _ = ∑ b : B, c' b • b.1 :=
              Finset.add_sum_erase Finset.univ (fun b : B ↦ c' b • b.1) (Finset.mem_univ b₀)
          _ = z := hc'z
      have hwrem_coneS : w + rem ∈ coneOfSet (S : Set (Fin p → ℕ)) :=
        (coneOfSet (S : Set (Fin p → ℕ))).add_mem
          (closure_le_coneOfSet _ (AddSubmonoid.subset_closure hwS)) hrem_coneS
      have hwrem_not_S : w + rem ∉ S := by
        intro hmemS
        have hyP : y ∈ P := (hYP hyY).1
        have hzP : z ∈ P := hz_split ▸ hP.2 y hyP (w + rem) hmemS
        exact hz_gap.2 (Or.inr hzP)
      exact ⟨y, hyY, w + rem, ⟨hwrem_coneS, hwrem_not_S⟩, hz_split⟩

end Ideals

end Papers.arxiv_2405_14648
