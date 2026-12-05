module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Binghui Peng, Hongxun Wu,
   "Theoretical limitations of multi-layer Transformer", arXiv:2412.02975,
   https://arxiv.org/abs/2412.02975. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02975.Defs
public import Papers.arxiv_2412_02975.Params
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Covering and Rectangular-Subset Lemmas (`arXiv:2412.02975`, §4.4)

This module proves the core combinatorial lemmas of Section 4.4 of Chen–Peng–Wu
(`arXiv:2412.02975`):

- **Counting functions with small novel image** (`card_fun_small_new_image_le`): upper bound on
  the number of functions `D → D` producing fewer than `r` values outside `J` on inputs `I`.
- **Lemma 4.6** (`lem_initial`): extracting `Z_1 ⊆ S` of size `x_1` covering at least `Θ_1`
  outputs on `Z_0`.
- **Lemma 4.15** (`lem_size_c`): bounding the bad function set `C` by `|ℬ| / Δ^2`.
- **Lemma 4.14** (`lem_sequence`): inductive construction of sequences `b_1, ..., b_x` and
  `𝒜_1 ⊇ ⋯ ⊇ 𝒜_x` via maximal disjoint-slice extraction and averaging.
- **Lemma 4.7** (`lem_joint_set`): extracting a rectangular subset `S_1 × S_2 ⊆ R_{≥ ℓ}` with
  large remaining entropy and cover size at least `Θ_ℓ`.
-/

public section

namespace Papers.arxiv_2412_02975

/-! ## General Counting Lemma for Functions with Small New Image -/

/-- Number of functions `f : D → D` mapping every element of `I` into `T` equals
`T.card ^ I.card * N ^ (N - I.card)` where `N = Fintype.card D`. -/
theorem card_fun_mapsTo {D : Type*} [Fintype D] [DecidableEq D] (I T : Finset D) :
    (Finset.univ.filter fun f : D → D ↦ ∀ d ∈ I, f d ∈ T).card =
      T.card ^ I.card * (Fintype.card D) ^ (Fintype.card D - I.card) := by
  classical
  -- Bijection with `(I → T) × (Iᶜ → D)`
  let e : {f : D → D // ∀ d ∈ I, f d ∈ T} ≃ (I → T) × ({d : D // d ∉ I} → D) :=
    { toFun := fun ⟨f, hf⟩ ↦ (fun d ↦ ⟨f d.1, hf d.1 d.2⟩, fun d ↦ f d.1)
      invFun := fun ⟨g, h⟩ ↦
        ⟨fun d ↦ if hd : d ∈ I then (g ⟨d, hd⟩).1 else h ⟨d, hd⟩, fun d hd ↦ by
          simp [hd]⟩
      left_inv := fun ⟨f, hf⟩ ↦ by
        ext d; by_cases hd : d ∈ I <;> simp [hd]
      right_inv := fun ⟨g, h⟩ ↦ by
        ext ⟨d, hd⟩
        · simp [hd]
        · simp [hd] }
  have hcard : (Finset.univ.filter fun f : D → D ↦ ∀ d ∈ I, f d ∈ T).card =
      Fintype.card {f : D → D // ∀ d ∈ I, f d ∈ T} := by
    rw [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_coe]
  congr 1
  have hcompl : Fintype.card {d : D // d ∉ I} = Fintype.card D - I.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [hcompl]

/-- **General counting bound for functions with bounded novel image**:
the number of functions `f : D → D` satisfying `(I.image f \ J).card < r` (for `r ≤ |D|`)
is at most `|D|^r * (|J| + r)^|I| * |D|^(|D| - |I|)`. -/
theorem card_fun_small_new_image_le {D : Type*} [Fintype D] [DecidableEq D]
    (I J : Finset D) {r : ℕ} (hr : r ≤ Fintype.card D) :
    (Finset.univ.filter fun f : D → D ↦ (I.image f \ J).card < r).card ≤
      (Fintype.card D) ^ r * (J.card + r) ^ I.card *
        (Fintype.card D) ^ (Fintype.card D - I.card) := by
  classical
  set N := Fintype.card D
  set bad := Finset.univ.filter fun f : D → D ↦ (I.image f \ J).card < r
  -- Every `f ∈ bad` maps `I` into `J ∪ V` for some `V ∈ powersetCard r univ`
  have hsub : bad ⊆ (Finset.powersetCard r (Finset.univ : Finset D)).biUnion
      fun V ↦ Finset.univ.filter fun f : D → D ↦ ∀ d ∈ I, f d ∈ J ∪ V := by
    intro f hf
    rw [Finset.mem_biUnion]
    have hlt : (I.image f \ J).card < r := (Finset.mem_filter.mp hf).2
    obtain ⟨V, hsubV, hVcard⟩ :=
      Finset.exists_superset_card_eq (le_of_lt hlt) (by simpa [N] using hr)
    refine ⟨V, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ V, hVcard⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun d hd ↦ ?_⟩
    rw [Finset.mem_union]
    by_cases hJ : f d ∈ J
    · exact Or.inl hJ
    · exact Or.inr (hsubV (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem f hd, hJ⟩))
  have hle1 : bad.card ≤
      ∑ V ∈ Finset.powersetCard r (Finset.univ : Finset D),
        (Finset.univ.filter fun f : D → D ↦ ∀ d ∈ I, f d ∈ J ∪ V).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hterm : ∀ V ∈ Finset.powersetCard r (Finset.univ : Finset D),
      (Finset.univ.filter fun f : D → D ↦ ∀ d ∈ I, f d ∈ J ∪ V).card ≤
        (J.card + r) ^ I.card * N ^ (N - I.card) := by
    intro V hV
    rw [card_fun_mapsTo]
    have hVcard : V.card = r := (Finset.mem_powersetCard.mp hV).2
    have hunion : (J ∪ V).card ≤ J.card + r := by
      calc (J ∪ V).card ≤ J.card + V.card := Finset.card_union_le J V
        _ = J.card + r := by rw [hVcard]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hunion _)
  have hle2 : bad.card ≤
      (Finset.powersetCard r (Finset.univ : Finset D)).card *
        ((J.card + r) ^ I.card * N ^ (N - I.card)) := by
    calc bad.card ≤ ∑ _V ∈ Finset.powersetCard r (Finset.univ : Finset D),
          ((J.card + r) ^ I.card * N ^ (N - I.card)) :=
          le_trans hle1 (Finset.sum_le_sum hterm)
      _ = _ := by simp
  have hchoose : (Finset.powersetCard r (Finset.univ : Finset D)).card ≤ N ^ r := by
    rw [Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_le_pow N r
  calc bad.card
      ≤ N ^ r * ((J.card + r) ^ I.card * N ^ (N - I.card)) :=
        le_trans hle2 (Nat.mul_le_mul_right _ hchoose)
    _ = N ^ r * (J.card + r) ^ I.card * N ^ (N - I.card) := by ring

/-! ## Lemma 4.6 (`lem:initial`): Choosing `Z_1 ⊆ S` in the Base Case -/

/-- **Lemma 4.6** (`lem:initial`): Given `Z_0 ⊆ Fin m` of size `x_0` and `S ⊆ (Fin m → Fin m)`
satisfying `|S| * 2^(2 B (n_1 ⋯ n_{L-1})) ≥ m^m` (`eq:initial1`), there exists a subset
`Z_1 ⊆ S` of cardinality `x_1` covering at least `Θ_1 = 8^(-L) x_0 x_1` distinct outputs on
`Z_0`. -/
theorem lem_initial {L B : ℕ} (hL : 2 ≤ L) (hB : 1 ≤ B)
    (Z₀ : Finset (Fin (paramM L B))) (hZ₀ : Z₀.card = paramX L B 0)
    (S : Finset (Fin (paramM L B) → Fin (paramM L B)))
    (hS : (paramM L B) ^ (paramM L B) ≤
      S.card * 2 ^ (2 * B * ∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j)) :
    ∃ Z₁ : Finset (Fin (paramM L B) → Fin (paramM L B)),
      Z₁ ⊆ S ∧ Z₁.card = paramX L B 1 ∧
        paramTheta L B 1 ≤ (Z₁.biUnion fun z₁ ↦ Z₀.image z₁).card := by
  classical
  let m := paramM L B
  let x₀ := paramX L B 0
  let x₁ := paramX L B 1
  let r := x₀ / 8 ^ L
  have hr_mul : r * 8 ^ L = x₀ := Nat.div_mul_cancel (eight_pow_L_dvd_paramX (by omega) (by omega))
  have hx₀_lt_m : x₀ < m := paramX_zero_lt_paramM hL hB
  have hr_le_m : r ≤ m := by
    have : r ≤ x₀ := Nat.div_le_self _ _
    omega
  have hx₁_pos : 0 < x₁ := paramX_pos (by omega) hB 1
  have hθ₁ : paramTheta L B 1 = r * x₁ := by
    have h1 := paramTheta_one (L := L) (B := B) hL
    have hpos : 0 < 8 ^ L := pow_pos (by norm_num) L
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [h1]
    symm
    calc r * x₁ * 8 ^ L = (r * 8 ^ L) * x₁ := by ring
      _ = x₀ * x₁ := by rw [hr_mul]
  -- Show `x₁ ≤ S.card` (needed to pad early-stopping greedy set to size `x₁`)
  have hx₁_le_S : x₁ ≤ S.card := by
    have hB_lt_x₀ : 2 * B * (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) < x₀ :=
      two_B_prod_nStep_lt_x0 hL hB
    have h2m : 2 ^ (2 * B * ∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) ≤ 2 ^ x₀ :=
      Nat.pow_le_pow_right (by norm_num) (le_of_lt hB_lt_x₀)
    have hS2 : m ^ m ≤ S.card * 2 ^ x₀ := le_trans hS (Nat.mul_le_mul_left _ h2m)
    have hm_ge_4 : 4 ≤ m := by
      have hK := paramK_ge_64 (L := L) (B := B) (by omega) hB
      have h1 : paramK L B ≤ m := by
        change paramK L B ≤ paramM L B
        rw [paramM_eq]
        exact le_trans (by simp)
          (Nat.pow_le_pow_right (paramK_pos (by omega) hB) (by omega : 1 ≤ _))
      omega
    have hx₁_le_m : x₁ ≤ m := by
      have := paramK_mul_x0_x1_le_paramM (L := L) (B := B) hL
      have hKx₀ : 1 ≤ paramK L B * x₀ :=
        Nat.mul_pos (paramK_pos (by omega) hB) (paramX_pos (by omega) hB 0)
      calc x₁ = 1 * x₁ := (one_mul _).symm
        _ ≤ (paramK L B * x₀) * x₁ := Nat.mul_le_mul_right _ hKx₀
        _ ≤ m := this
    have hpow : x₁ * 2 ^ x₀ ≤ m ^ m := by
      calc x₁ * 2 ^ x₀ ≤ m * 2 ^ x₀ := Nat.mul_le_mul_right _ hx₁_le_m
        _ ≤ m * m ^ x₀ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = m ^ (x₀ + 1) := by rw [pow_succ']
        _ ≤ m ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 0 < 2 ^ x₀ := pow_pos (by norm_num) _
    nlinarith
  -- Key step: if `D ⊆ S` covers `< Θ_1` elements, some `ζ ∈ S` adds `≥ r` new elements
  have hstep : ∀ D : Finset (Fin m → Fin m), D ⊆ S →
      (D.biUnion fun z₁ ↦ Z₀.image z₁).card < paramTheta L B 1 →
      ∃ ζ ∈ S, r ≤ (Z₀.image ζ \ (D.biUnion fun z₁ ↦ Z₀.image z₁)).card := by
    intro D _ hJlt
    by_contra hno
    push Not at hno
    set J := D.biUnion fun z₁ ↦ Z₀.image z₁
    have hSsub : S ⊆ Finset.univ.filter fun f : Fin m → Fin m ↦ (Z₀.image f \ J).card < r := by
      intro f hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno f hf⟩
    have hScard : S.card ≤ m ^ r * (J.card + r) ^ x₀ * m ^ (m - x₀) := by
      have hcnt := card_fun_small_new_image_le Z₀ J (r := r) (by simpa [m] using hr_le_m)
      have hle := le_trans (Finset.card_le_card hSsub) hcnt
      simpa only [Fintype.card_fin, hZ₀] using hle
    -- Bound `J.card + r ≤ 2 * r * x₁`
    have hJr : J.card + r ≤ 2 * r * x₁ := by
      have h1 : J.card < r * x₁ := by rw [← hθ₁]; exact hJlt
      have h2 : r ≤ r * x₁ := Nat.le_mul_of_pos_right r hx₁_pos
      linarith
    -- Show `S.card * 2 ^ x₀ ≤ m ^ m`
    have hS2 : S.card * 2 ^ x₀ ≤ m ^ m := by
      have hcore : m ^ r * (J.card + r) ^ x₀ * 2 ^ x₀ ≤ m ^ x₀ := by
        calc m ^ r * (J.card + r) ^ x₀ * 2 ^ x₀
            = m ^ r * ((J.card + r) * 2) ^ x₀ := by rw [mul_pow]; ring
          _ ≤ m ^ r * (4 * r * x₁) ^ x₀ := by
              refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
              linarith
          _ = (m * (4 * r * x₁) ^ (8 ^ L)) ^ r := by
              symm
              rw [mul_pow, ← pow_mul, show 8 ^ L * r = x₀ by linarith [hr_mul]]
          _ ≤ (m ^ (8 ^ L)) ^ r := Nat.pow_le_pow_left (base_counting_ineq hL hB) r
          _ = m ^ x₀ := by rw [← pow_mul, show 8 ^ L * r = x₀ by linarith [hr_mul]]
      calc S.card * 2 ^ x₀
          ≤ (m ^ r * (J.card + r) ^ x₀ * m ^ (m - x₀)) * 2 ^ x₀ :=
            Nat.mul_le_mul_right _ hScard
        _ = (m ^ r * (J.card + r) ^ x₀ * 2 ^ x₀) * m ^ (m - x₀) := by ring
        _ ≤ m ^ x₀ * m ^ (m - x₀) := Nat.mul_le_mul_right _ hcore
        _ = m ^ m := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hx₀_lt_m)]
    -- Contradict `hS` using `2 * B * prod n_j < x₀` and `S.card > 0`
    have hB_lt : 2 * B * (∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) < x₀ :=
      two_B_prod_nStep_lt_x0 hL hB
    have hSpos : 0 < S.card := lt_of_lt_of_le hx₁_pos hx₁_le_S
    have hpow_lt : 2 ^ (2 * B * ∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) < 2 ^ x₀ :=
      Nat.pow_lt_pow_right (by norm_num) hB_lt
    have hlt : S.card * 2 ^ (2 * B * ∏ j ∈ Finset.Icc 1 (L - 1), paramNStep L B j) <
        S.card * 2 ^ x₀ := Nat.mul_lt_mul_of_pos_left hpow_lt hSpos
    have hcontra : m ^ m < m ^ m := lt_of_le_of_lt hS (lt_of_lt_of_le hlt hS2)
    exact lt_irrefl _ hcontra
  -- Inductive greedy construction up to `k ≤ x₁`:
  -- either `|D| = k` with cover `≥ k * r`, or `|D| ≤ k` with cover `≥ Θ_1`
  have hgreedy : ∀ k : ℕ, k ≤ x₁ →
      ∃ D : Finset (Fin m → Fin m), D ⊆ S ∧
        ((D.card = k ∧ k * r ≤ (D.biUnion fun z₁ ↦ Z₀.image z₁).card) ∨
         (D.card ≤ k ∧ paramTheta L B 1 ≤ (D.biUnion fun z₁ ↦ Z₀.image z₁).card)) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨∅, Finset.empty_subset _, Or.inl ⟨by simp, by simp⟩⟩
    | succ t ih =>
      obtain ⟨D, hDS, hcase⟩ := ih (by omega)
      rcases hcase with ⟨hcard, hcov⟩ | ⟨hcard, hcov⟩
      · by_cases hdone : paramTheta L B 1 ≤ (D.biUnion fun z₁ ↦ Z₀.image z₁).card
        · exact ⟨D, hDS, Or.inr ⟨by omega, hdone⟩⟩
        · obtain ⟨ζ, hζS, hζnew⟩ := hstep D hDS (not_le.mp hdone)
          have hζ_not : ζ ∉ D := by
            intro hmem
            have hsub : Z₀.image ζ ⊆ D.biUnion fun z₁ ↦ Z₀.image z₁ :=
              Finset.subset_biUnion_of_mem (fun z₁ ↦ Z₀.image z₁) hmem
            have hempty : Z₀.image ζ \ (D.biUnion fun z₁ ↦ Z₀.image z₁) = ∅ :=
              Finset.sdiff_eq_empty_iff_subset.mpr hsub
            rw [hempty, Finset.card_empty] at hζnew
            have hr_pos : 0 < r := by
              have hx₀_pos := paramX_pos (L := L) (B := B) (by omega) hB 0
              rcases Nat.eq_zero_or_pos r with hr0 | hrp
              · rw [hr0, zero_mul] at hr_mul; omega
              · exact hrp
            omega
          refine ⟨insert ζ D, Finset.insert_subset hζS hDS, Or.inl ⟨?_, ?_⟩⟩
          · rw [Finset.card_insert_of_notMem hζ_not, hcard]
          · rw [Finset.biUnion_insert]
            have hunion : (Z₀.image ζ) ∪ (D.biUnion fun z₁ ↦ Z₀.image z₁) =
                (D.biUnion fun z₁ ↦ Z₀.image z₁) ∪
                  (Z₀.image ζ \ (D.biUnion fun z₁ ↦ Z₀.image z₁)) := by
              ext u; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
            have hcard_u : ((Z₀.image ζ) ∪ (D.biUnion fun z₁ ↦ Z₀.image z₁)).card =
                (D.biUnion fun z₁ ↦ Z₀.image z₁).card +
                  (Z₀.image ζ \ (D.biUnion fun z₁ ↦ Z₀.image z₁)).card := by
              rw [hunion, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
            rw [hcard_u, Nat.succ_mul]
            omega
      · exact ⟨D, hDS, Or.inr ⟨by omega, hcov⟩⟩
  obtain ⟨D, hDS, hcase⟩ := hgreedy x₁ le_rfl
  rcases hcase with ⟨hcard, hcov⟩ | ⟨hcard, hcov⟩
  · exact ⟨D, hDS, hcard, by rw [hθ₁, mul_comm]; exact hcov⟩
  · -- Pad `D` with `x₁ - D.card` arbitrary elements of `S \ D`
    have hrem_le : x₁ - D.card ≤ (S \ D).card := by
      rw [Finset.card_sdiff_of_subset hDS]
      omega
    obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hrem_le
    refine ⟨D ∪ W, Finset.union_subset hDS (Finset.Subset.trans hWsub Finset.sdiff_subset), ?_, ?_⟩
    · have hdisj : Disjoint D W :=
        Disjoint.mono_right hWsub disjoint_sdiff_self_right
      rw [Finset.card_union_of_disjoint hdisj, hWcard]
      omega
    · exact le_trans hcov (Finset.card_le_card
        (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left))

/-! ## Lemma 4.15 (`lem:size-c`): Bounding the Bad Function Set `C` -/

/-- Image `I(b)` of `b : Fin N_{ℓ-1} → Fin N_{ℓ-1}` on `I_{ℓ-1} × [n_{ℓ-1}]` (§4.4). -/
def fnImage {L : ℕ} (P : SeqCompParams L) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (Iprev : Finset (Fin (P.N (ℓ - 2)))) (b : Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1))) :
    Finset (Fin (P.N (ℓ - 1))) :=
  (Iprev ×ˢ (Finset.univ : Finset (Fin (P.nStep ⟨ℓ - 2, by omega⟩)))).image
    fun p ↦ b (Fin.cast (congrArg P.N (by omega)) (P.pairIdx (ℓ - 2) (by omega) p))

/-- Characterization of `fnImage` as an explicit image over `Iprev × [n_{ℓ-1}]`. -/
theorem fnImage_eq {L : ℕ} (P : SeqCompParams L) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (Iprev : Finset (Fin (P.N (ℓ - 2)))) (b : Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1))) :
    fnImage P hℓ2 hℓL Iprev b =
      (Iprev ×ˢ (Finset.univ : Finset (Fin (P.nStep ⟨ℓ - 2, by omega⟩)))).image
        fun p ↦ b (Fin.cast (congrArg P.N (by omega)) (P.pairIdx (ℓ - 2) (by omega) p)) := by rfl

/-- **Lemma 4.15** (`lem:size-c`): For `2 ≤ ℓ < L`, if
`Θ_{ℓ-1} ≤ |I_{ℓ-1}| ≤ (x_0 ⋯ x_{ℓ-1})(n_1 ⋯ n_{ℓ-2})` and `|J_t| ≤ t * n_{ℓ-1} * |I_{ℓ-1}|`
with `t < x_ℓ`, then the set
`C = {b ∈ A_ℓ | |I(b) \ J_t| < 8^(-L) * n_{ℓ-1} * |I_{ℓ-1}|}` satisfies `|C| * Δ_ℓ^2 ≤ |A_ℓ|`. -/
theorem lem_size_c {L B ℓ : ℕ} (hL : 3 ≤ L) (hB : 1 ≤ B) (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (Iprev : Finset (Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 2))))
    (hI_lo : paramTheta L B (ℓ - 1) ≤ Iprev.card)
    (hI_hi : Iprev.card ≤ (∏ j ∈ Finset.range ℓ, paramX L B j) *
      (∏ j ∈ Finset.Icc 1 (ℓ - 2), paramNStep L B j))
    (J : Finset (Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 1))))
    (t : ℕ) (ht : t < paramX L B ℓ)
    (hJ : J.card ≤ t * paramNStep L B (ℓ - 1) * Iprev.card) :
    (Finset.univ.filter fun b :
        Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 1)) →
        Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 1)) ↦
        (fnImage (SeqCompParams.canonical L B (by omega) hB) hℓ2 hℓL Iprev b \ J).card <
          (paramNStep L B (ℓ - 1) / 8 ^ L) * Iprev.card).card *
      (paramDelta L B ℓ) ^ 2 ≤
      Fintype.card
        (Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 1)) →
          Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 1))) := by
  classical
  let P := SeqCompParams.canonical L B (by omega) hB
  let N := P.N (ℓ - 1)
  have hN_eq : N = paramN L B (ℓ - 1) := SeqCompParams.canonical_N (by omega) hB (by omega)
  have hNstep_eq : P.nStep ⟨ℓ - 2, by omega⟩ = paramNStep L B (ℓ - 1) := by
    dsimp only [P]
    rw [SeqCompParams.canonical_nStep]
    congr 1; dsimp only; omega
  let pairToN : Fin (P.N (ℓ - 2)) × Fin (P.nStep ⟨ℓ - 2, by omega⟩) → Fin N :=
    fun p ↦ Fin.cast (congrArg P.N (by omega)) (P.pairIdx (ℓ - 2) (by omega) p)
  have hpair_inj : Function.Injective pairToN := by
    intro p₁ p₂ h
    have h' : P.pairIdx (ℓ - 2) (by omega) p₁ = P.pairIdx (ℓ - 2) (by omega) p₂ := by
      exact Fin.ext (by simpa [pairToN, Fin.ext_iff] using h)
    exact (P.pairIdx (ℓ - 2) (by omega)).injective h'
  set Ipair : Finset (Fin N) :=
    (Iprev ×ˢ (Finset.univ : Finset (Fin (P.nStep ⟨ℓ - 2, by omega⟩)))).image pairToN
  have hIpair_card : Ipair.card = paramNStep L B (ℓ - 1) * Iprev.card := by
    rw [Finset.card_image_of_injective _ hpair_inj,
      Finset.card_product, Finset.card_univ, Fintype.card_fin, hNstep_eq, mul_comm]
  have hfnImage_eq : ∀ b : Fin N → Fin N,
      fnImage P hℓ2 hℓL Iprev b = Ipair.image b := by
    intro b; unfold fnImage; rw [Finset.image_image]; rfl
  set M := paramNStep L B (ℓ - 1) * Iprev.card
  set r := (paramNStep L B (ℓ - 1) / 8 ^ L) * Iprev.card
  have hr_mul : r * 8 ^ L = M := by
    have hd : 8 ^ L ∣ paramNStep L B (ℓ - 1) := eight_pow_L_dvd_paramNStep (by omega) (by omega)
    calc r * 8 ^ L = (paramNStep L B (ℓ - 1) / 8 ^ L * 8 ^ L) * Iprev.card := by ring
      _ = paramNStep L B (ℓ - 1) * Iprev.card := by rw [Nat.div_mul_cancel hd]
  have hM_le_N : M ≤ N := by
    calc M = Ipair.card := hIpair_card.symm
      _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = N := by simp
  have hr_le_N : r ≤ N := by
    have : r ≤ M := by
      have : 1 ≤ 8 ^ L := Nat.one_le_pow _ _ (by norm_num)
      calc r = r * 1 := (mul_one _).symm
        _ ≤ r * 8 ^ L := Nat.mul_le_mul_left _ this
        _ = M := hr_mul
    omega
  -- Apply `card_fun_small_new_image_le`
  set C := Finset.univ.filter fun b : Fin N → Fin N ↦ (Ipair.image b \ J).card < r
  have hC_eq : (Finset.univ.filter fun b : Fin N → Fin N ↦
      (fnImage P hℓ2 hℓL Iprev b \ J).card < r) = C := by
    ext b; simp [C, hfnImage_eq]
  rw [hC_eq]
  have hC_le : C.card ≤ N ^ r * (J.card + r) ^ M * N ^ (N - M) := by
    have h := card_fun_small_new_image_le Ipair J (r := r) (by simpa using hr_le_N)
    simpa [C, hIpair_card, M] using h
  -- Bound `J.card + r ≤ paramX L B ℓ * M`
  have hJr : J.card + r ≤ paramX L B ℓ * M := by
    have hrM : r ≤ M := by
      have : 1 ≤ 8 ^ L := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    have hJt : J.card ≤ t * M := by simpa [M, mul_assoc] using hJ
    calc J.card + r ≤ t * M + M := Nat.add_le_add hJt hrM
      _ = (t + 1) * M := by ring
      _ ≤ paramX L B ℓ * M := Nat.mul_le_mul_right M (by omega)
  -- Show `N ^ r * (J.card + r) ^ M * 2 ^ M ≤ N ^ M`
  have hcore : N ^ r * (J.card + r) ^ M * 2 ^ M ≤ N ^ M := by
    have h2Jr : 2 * (J.card + r) ≤
        2 * paramX L B ℓ * paramNStep L B (ℓ - 1) *
          ((∏ j ∈ Finset.range ℓ, paramX L B j) *
            (∏ j ∈ Finset.Icc 1 (ℓ - 2), paramNStep L B j)) := by
      calc 2 * (J.card + r) ≤ 2 * (paramX L B ℓ * M) := Nat.mul_le_mul_left 2 hJr
        _ = 2 * paramX L B ℓ * paramNStep L B (ℓ - 1) * Iprev.card := by simp only [M]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ hI_hi
    calc N ^ r * (J.card + r) ^ M * 2 ^ M
        = N ^ r * (2 * (J.card + r)) ^ M := by rw [mul_pow]; ring
      _ ≤ (paramN L B (ℓ - 1)) ^ r *
            (2 * paramX L B ℓ * paramNStep L B (ℓ - 1) *
              ((∏ j ∈ Finset.range ℓ, paramX L B j) *
                (∏ j ∈ Finset.Icc 1 (ℓ - 2), paramNStep L B j))) ^ M := by
          rw [hN_eq]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2Jr M)
      _ = (paramN L B (ℓ - 1) *
            (2 * paramX L B ℓ * paramNStep L B (ℓ - 1) *
              ((∏ j ∈ Finset.range ℓ, paramX L B j) *
                (∏ j ∈ Finset.Icc 1 (ℓ - 2), paramNStep L B j))) ^ (8 ^ L)) ^ r := by
          symm
          rw [mul_pow, ← pow_mul, show 8 ^ L * r = M by linarith [hr_mul]]
      _ ≤ ((paramN L B (ℓ - 1)) ^ (8 ^ L)) ^ r :=
          Nat.pow_le_pow_left (inductive_counting_ineq hL hB hℓ2 hℓL) r
      _ = N ^ M := by rw [← pow_mul, show 8 ^ L * r = M by linarith [hr_mul], hN_eq]
  -- Show `(paramDelta L B ℓ) ^ 2 ≤ 2 ^ M`
  have hDelta2 : (paramDelta L B ℓ) ^ 2 ≤ 2 ^ M := by
    rw [paramDelta_eq, ← pow_mul, mul_comm (deltaExp L B ℓ) 2]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    calc 2 * deltaExp L B ℓ
        ≤ paramNStep L B (ℓ - 1) * paramTheta L B (ℓ - 1) :=
          two_deltaExp_le_nStep_mul_theta hL hB hℓ2 hℓL
      _ ≤ paramNStep L B (ℓ - 1) * Iprev.card := Nat.mul_le_mul_left _ hI_lo
  -- Combine
  have hcardB : Fintype.card (Fin N → Fin N) = N ^ N := by simp
  rw [hcardB]
  calc C.card * (paramDelta L B ℓ) ^ 2
      ≤ C.card * 2 ^ M := Nat.mul_le_mul_left _ hDelta2
    _ ≤ (N ^ r * (J.card + r) ^ M * N ^ (N - M)) * 2 ^ M := Nat.mul_le_mul_right _ hC_le
    _ = (N ^ r * (J.card + r) ^ M * 2 ^ M) * N ^ (N - M) := by ring
    _ ≤ N ^ M * N ^ (N - M) := Nat.mul_le_mul_right _ hcore
    _ = N ^ N := by rw [← pow_add, Nat.add_sub_of_le hM_le_N]

/-! ## Lemma 4.14 (`lem:sequence`) and Lemma 4.7 (`lem:joint-set`) -/

/-- Helper bound: `1 / 4 ≤ (1 - 1 / x)^t` for `t < x` and `2 ≤ x`. -/
private theorem one_fourth_le_one_sub_inv_pow {x t : ℕ} (hx : 2 ≤ x) (ht : t < x) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (x : ℝ)) ^ t := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  have hxm1_pos : (0 : ℝ) < (x : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    linarith
  have h1sub_pos : (0 : ℝ) < 1 - 1 / (x : ℝ) := by
    rw [one_sub_div (ne_of_gt hx_pos)]
    exact div_pos hxm1_pos hx_pos
  have hinv : (1 - 1 / (x : ℝ))⁻¹ = 1 + 1 / ((x : ℝ) - 1) := by
    field_simp
    ring
  have hle_exp : (1 - 1 / (x : ℝ))⁻¹ ≤ Real.exp (1 / ((x : ℝ) - 1)) := by
    rw [hinv]
    simpa [add_comm] using Real.add_one_le_exp (1 / ((x : ℝ) - 1))
  have hpow_le : ((1 - 1 / (x : ℝ))⁻¹) ^ t ≤ Real.exp 1 := by
    calc ((1 - 1 / (x : ℝ))⁻¹) ^ t
        ≤ (Real.exp (1 / ((x : ℝ) - 1))) ^ t :=
          pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt h1sub_pos)) hle_exp t
      _ = Real.exp ((t : ℝ) * (1 / ((x : ℝ) - 1))) := (Real.exp_nat_mul _ t).symm
      _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.mpr ?_
          have ht_le : (t : ℝ) ≤ (x : ℝ) - 1 := by
            have : t + 1 ≤ x := ht
            have : (t : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast this
            linarith
          rw [mul_one_div, div_le_one hxm1_pos]
          exact ht_le
  have hexp4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  have hpow4 : ((1 - 1 / (x : ℝ))⁻¹) ^ t ≤ 4 := le_trans hpow_le hexp4
  rw [inv_pow] at hpow4
  have hpos_p : (0 : ℝ) < (1 - 1 / (x : ℝ)) ^ t := pow_pos h1sub_pos t
  rw [inv_le_comm₀ hpos_p (by norm_num)] at hpow4
  linarith

/-- One inductive step of Lemma 4.14 (`lem:sequence`), formulated abstractly over finite types
`𝒜` and `ℬ` with bad set `C ⊆ ℬ` of size `|C| * Δ^2 ≤ |ℬ|`. -/
theorem greedy_slice_step {α β : Type*} [Fintype β]
    [DecidableEq α]
    (R : β → Finset α) (At : Finset α) (C : Finset β) (x Δ t : ℕ)
    (hx : 2 ≤ x) (ht : t < x) (hΔ_pos : 0 < Δ) (h8x : 8 * x ≤ Δ)
    (hAt_pos : 0 < At.card) (hB_pos : 0 < Fintype.card β)
    (hC : C.card * Δ ^ 2 ≤ Fintype.card β)
    (hsum : (1 - 1 / (x : ℝ)) ^ t * ((At.card : ℝ) * (Fintype.card β : ℝ) / (Δ : ℝ)) ≤
      ∑ b : β, ((R b ∩ At).card : ℝ)) :
    ∃ (bNext : β) (Anext : Finset α),
      Anext ⊆ At ∧
      (At.card : ℝ) / ((Δ : ℝ) ^ 2) ≤ (Anext.card : ℝ) ∧
      Anext ⊆ R bNext ∧
      bNext ∉ C ∧
      (1 - 1 / (x : ℝ)) ^ (t + 1) * ((Anext.card : ℝ) * (Fintype.card β : ℝ) / (Δ : ℝ)) ≤
        ∑ b : β, ((R b ∩ Anext).card : ℝ) := by
  classical
  set R' : β → Finset α := fun b ↦ R b ∩ At
  set R'' : β → Finset α := fun b ↦ if b ∈ C then ∅ else R' b
  have hΔr_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ_pos
  have hΔ2_pos : (0 : ℝ) < (Δ : ℝ) ^ 2 := sq_pos_of_pos hΔr_pos
  -- Bound `∑ b, |R'' b|`
  have hR''_sum : (1 - 1 / (x : ℝ)) ^ t * ((At.card : ℝ) * (Fintype.card β : ℝ) / (Δ : ℝ)) -
      ((Fintype.card β : ℝ) / (Δ : ℝ) ^ 2) * (At.card : ℝ) ≤
      ∑ b : β, ((R'' b).card : ℝ) := by
    have hsplit : ∑ b : β, ((R' b).card : ℝ) =
        (∑ b : β, ((R'' b).card : ℝ)) + ∑ b ∈ C, ((R' b).card : ℝ) := by
      have h1 : ∀ b : β, ((R' b).card : ℝ) =
          ((R'' b).card : ℝ) + if b ∈ C then ((R' b).card : ℝ) else 0 := by
        intro b; by_cases hb : b ∈ C <;> simp [R'', hb]
      calc ∑ b : β, ((R' b).card : ℝ)
          = ∑ b : β, (((R'' b).card : ℝ) + if b ∈ C then ((R' b).card : ℝ) else 0) :=
            Finset.sum_congr rfl fun b _ ↦ h1 b
        _ = (∑ b : β, ((R'' b).card : ℝ)) + ∑ b ∈ C, ((R' b).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    have hCsum : ∑ b ∈ C, ((R' b).card : ℝ) ≤ (C.card : ℝ) * (At.card : ℝ) := by
      calc ∑ b ∈ C, ((R' b).card : ℝ)
          ≤ ∑ _b ∈ C, (At.card : ℝ) := Finset.sum_le_sum fun b _ ↦ by
            exact_mod_cast Finset.card_le_card Finset.inter_subset_right
        _ = (C.card : ℝ) * (At.card : ℝ) := by simp
    have hCr : (C.card : ℝ) ≤ (Fintype.card β : ℝ) / (Δ : ℝ) ^ 2 := by
      rw [le_div_iff₀ hΔ2_pos]
      exact_mod_cast hC
    have hCbound : ∑ b ∈ C, ((R' b).card : ℝ) ≤
        ((Fintype.card β : ℝ) / (Δ : ℝ) ^ 2) * (At.card : ℝ) :=
      le_trans hCsum (mul_le_mul_of_nonneg_right hCr (Nat.cast_nonneg _))
    linarith
  -- Good decompositions of `O ⊆ At` into disjoint slices `O_k ⊆ R'' (b_k)` of size `≥ |At|/Δ^2`
  let IsGood (O : Finset α) : Prop :=
    O ⊆ At ∧ ∃ (m : ℕ) (bs : Fin m → β) (Os : Fin m → Finset α),
      (∀ k, bs k ∉ C) ∧
      (∀ k, Os k ⊆ R'' (bs k)) ∧
      (∀ k, (At.card : ℝ) / (Δ : ℝ) ^ 2 ≤ (Os k).card) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (Os k₁) (Os k₂)) ∧
      O = Finset.univ.biUnion Os
  let goodSets : Finset (Finset α) := At.powerset.filter IsGood
  have hgoodNE : goodSets.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      Finset.empty_subset _, 0, Fin.elim0, Fin.elim0,
      fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
      fun k ↦ Fin.elim0 k, by simp⟩⟩
  obtain ⟨O, hO_mem, hO_max⟩ := Finset.exists_max_image goodSets Finset.card hgoodNE
  have hO_good : IsGood O := (Finset.mem_filter.mp hO_mem).2
  obtain ⟨hO_sub, m, bs, Os, hbsC, hOs_sub, hOs_card, hOs_disj, hO_eq⟩ := hO_good
  -- Maximality implies every `b` has `|R'' b \ O| < |At| / Δ^2`
  have hrem_lt : ∀ b : β, ((R'' b \ O).card : ℝ) < (At.card : ℝ) / (Δ : ℝ) ^ 2 := by
    intro b
    by_contra hge
    push Not at hge
    have hbC : b ∉ C := by
      intro hbC
      have h0 : R'' b = ∅ := by simp [R'', hbC]
      rw [h0, Finset.empty_sdiff, Finset.card_empty] at hge
      have hpos : (0 : ℝ) < (At.card : ℝ) / (Δ : ℝ) ^ 2 :=
        div_pos (by exact_mod_cast hAt_pos) hΔ2_pos
      linarith
    have hnew_pos : 0 < (R'' b \ O).card := by
      have hpos : (0 : ℝ) < (At.card : ℝ) / (Δ : ℝ) ^ 2 :=
        div_pos (by exact_mod_cast hAt_pos) hΔ2_pos
      have : (0 : ℝ) < ((R'' b \ O).card : ℝ) := lt_of_lt_of_le hpos hge
      exact_mod_cast this
    -- Append `R'' b \ O` to `(bs, Os)` to get a strictly larger good set `O' = O ∪ (R'' b \ O)`
    set O' := O ∪ (R'' b \ O)
    have hO'_sub : O' ⊆ At := by
      refine Finset.union_subset hO_sub ?_
      refine Finset.Subset.trans Finset.sdiff_subset ?_
      simp only [R'', hbC, ↓reduceIte, R']
      exact Finset.inter_subset_right
    have hO'_good : IsGood O' := by
      refine ⟨hO'_sub, m + 1, Fin.snoc bs b, Fin.snoc Os (R'' b \ O), ?_, ?_, ?_, ?_, ?_⟩
      · intro k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simpa using hbC
        · simpa using hbsC i
      · intro k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp
        · simpa using hOs_sub i
      · intro k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simpa using hge
        · simpa using hOs_card i
      · intro k₁ k₂
        refine Fin.lastCases ?_ (fun i₁ ↦ ?_) k₁
        · refine Fin.lastCases ?_ (fun i₂ _ ↦ ?_) k₂
          · intro h; exact absurd rfl h
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rw [Finset.disjoint_left]
            intro a ha1 ha2
            have haO : a ∈ O := by
              rw [hO_eq]; exact Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ _, ha2⟩
            exact (Finset.mem_sdiff.mp ha1).2 haO
        · refine Fin.lastCases ?_ (fun i₂ hne ↦ ?_) k₂
          · intro _
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rw [Finset.disjoint_right]
            intro a ha1 ha2
            have haO : a ∈ O := by
              rw [hO_eq]; exact Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ _, ha2⟩
            exact (Finset.mem_sdiff.mp ha1).2 haO
          · simp only [Fin.snoc_castSucc]
            exact hOs_disj i₁ i₂ (fun h ↦ hne (congrArg Fin.castSucc h))
      · ext a
        simp only [O', Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro (haO | haNew)
          · rw [hO_eq] at haO
            obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp haO
            exact ⟨i.castSucc, by simpa using hi⟩
          · exact ⟨Fin.last m, by simpa using haNew⟩
        · rintro ⟨k, hk⟩
          refine Fin.lastCases ?_ (fun i ↦ ?_) k hk
          · intro h; exact Or.inr (by simpa using h)
          · intro h
            exact Or.inl (by
              rw [hO_eq]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa using h⟩)
    have hO'_mem : O' ∈ goodSets :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hO'_sub, hO'_good⟩
    have hle := hO_max O' hO'_mem
    have hcard_O' : O'.card = O.card + (R'' b \ O).card :=
      Finset.card_union_of_disjoint disjoint_sdiff_self_right
    omega
  -- Bound `∑ b, |R'' b ∩ O|`
  have hO_sum : (1 - 1 / (x : ℝ)) ^ (t + 1) * ((At.card : ℝ) * (Fintype.card β : ℝ) / (Δ : ℝ)) ≤
      ∑ b : β, ((R'' b ∩ O).card : ℝ) := by
    have hdecomp : ∑ b : β, ((R'' b).card : ℝ) =
        (∑ b : β, ((R'' b ∩ O).card : ℝ)) + ∑ b : β, ((R'' b \ O).card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have := Finset.card_sdiff_add_card_inter (R'' b) O
      have : (R'' b).card = (R'' b ∩ O).card + (R'' b \ O).card := by omega
      exact_mod_cast this
    have hsdiff_sum : ∑ b : β, ((R'' b \ O).card : ℝ) ≤
        (Fintype.card β : ℝ) * ((At.card : ℝ) / (Δ : ℝ) ^ 2) := by
      calc ∑ b : β, ((R'' b \ O).card : ℝ)
          ≤ ∑ _b : β, ((At.card : ℝ) / (Δ : ℝ) ^ 2) :=
            Finset.sum_le_sum fun b _ ↦ le_of_lt (hrem_lt b)
        _ = (Fintype.card β : ℝ) * ((At.card : ℝ) / (Δ : ℝ) ^ 2) := by simp
    -- Use `1/4 ≤ (1 - 1/x)^t` and `8*x ≤ Δ`
    have h14 := one_fourth_le_one_sub_inv_pow hx ht
    have h8xr : (8 : ℝ) * (x : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast h8x
    have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
    have h2Δ : (2 : ℝ) / (Δ : ℝ) ≤ (1 - 1 / (x : ℝ)) ^ t * (1 / (x : ℝ)) := by
      have h2_8x : (2 : ℝ) / (Δ : ℝ) ≤ (2 : ℝ) / ((8 : ℝ) * (x : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h8xr
      have h28 : (2 : ℝ) / ((8 : ℝ) * (x : ℝ)) = (1 / 4 : ℝ) * (1 / (x : ℝ)) := by ring
      rw [h28] at h2_8x
      exact le_trans h2_8x (mul_le_mul_of_nonneg_right h14 (by positivity))
    have hstep_ineq : (1 - 1 / (x : ℝ)) ^ (t + 1) ≤ (1 - 1 / (x : ℝ)) ^ t - 2 / (Δ : ℝ) := by
      rw [pow_succ]
      linarith
    have hABΔ_nonneg : (0 : ℝ) ≤ (At.card : ℝ) * (Fintype.card β : ℝ) / (Δ : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hstep_ineq hABΔ_nonneg
    have hrw : ((1 - 1 / (x : ℝ)) ^ t - 2 / (Δ : ℝ)) *
        ((At.card : ℝ) * (Fintype.card β : ℝ) / (Δ : ℝ)) =
        (1 - 1 / (x : ℝ)) ^ t * ((At.card : ℝ) * (Fintype.card β : ℝ) / (Δ : ℝ)) -
          ((Fintype.card β : ℝ) / (Δ : ℝ) ^ 2) * (At.card : ℝ) -
          (Fintype.card β : ℝ) * ((At.card : ℝ) / (Δ : ℝ) ^ 2) := by
      field_simp; ring
    linarith
  -- Show `O.Nonempty` (so `m > 0`) and average over `k : Fin m`
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  have h1sub_pos : (0 : ℝ) < 1 - 1 / (x : ℝ) := by
    have : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    rw [one_sub_div (ne_of_gt hx_pos)]; exact div_pos (by linarith) hx_pos
  have hpos_lhs : (0 : ℝ) <
      (1 - 1 / (x : ℝ)) ^ (t + 1) * ((At.card : ℝ) * (Fintype.card β : ℝ) / (Δ : ℝ)) := by
    have hAt_r : (0 : ℝ) < (At.card : ℝ) := by exact_mod_cast hAt_pos
    have hB_r : (0 : ℝ) < (Fintype.card β : ℝ) := by exact_mod_cast hB_pos
    exact mul_pos (pow_pos h1sub_pos _) (div_pos (mul_pos hAt_r hB_r) hΔr_pos)
  have hO_card_eq : (O.card : ℝ) = ∑ k : Fin m, ((Os k).card : ℝ) := by
    rw [hO_eq, Finset.card_biUnion (fun i _ j _ hij ↦ hOs_disj i j hij)]
    exact_mod_cast rfl
  have hO_le_At : (O.card : ℝ) ≤ (At.card : ℝ) := by exact_mod_cast Finset.card_le_card hO_sub
  have hO_sum_split : ∑ b : β, ((R'' b ∩ O).card : ℝ) =
      ∑ k : Fin m, ∑ b : β, ((R'' b ∩ Os k).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hinter : R'' b ∩ O = Finset.univ.biUnion fun k : Fin m ↦ R'' b ∩ Os k := by
      rw [hO_eq, Finset.inter_biUnion]
    rw [hinter, Finset.card_biUnion]
    · exact_mod_cast rfl
    · intro i _ j _ hij
      exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hOs_disj i j hij)
  have hm_nonempty : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hO_sum_split, hemp, Finset.sum_empty] at hO_sum
    linarith
  have havg_sum : ∑ k : Fin m,
        (1 - 1 / (x : ℝ)) ^ (t + 1) * (((Os k).card : ℝ) * (Fintype.card β : ℝ) / (Δ : ℝ)) ≤
      ∑ k : Fin m, ∑ b : β, ((R'' b ∩ Os k).card : ℝ) := by
    have hfac : ∑ k : Fin m,
        (1 - 1 / (x : ℝ)) ^ (t + 1) * (((Os k).card : ℝ) * (Fintype.card β : ℝ) / (Δ : ℝ)) =
        (1 - 1 / (x : ℝ)) ^ (t + 1) * ((O.card : ℝ) * (Fintype.card β : ℝ) / (Δ : ℝ)) := by
      simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← hO_card_eq]
    rw [hfac, ← hO_sum_split]
    have hleO : (1 - 1 / (x : ℝ)) ^ (t + 1) * ((O.card : ℝ) * (Fintype.card β : ℝ) / (Δ : ℝ)) ≤
        (1 - 1 / (x : ℝ)) ^ (t + 1) * ((At.card : ℝ) * (Fintype.card β : ℝ) / (Δ : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (pow_pos h1sub_pos _))
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hO_le_At (Nat.cast_nonneg _))
        (le_of_lt hΔr_pos)
    exact le_trans hleO hO_sum
  obtain ⟨k, _, hk⟩ := Finset.exists_le_of_sum_le hm_nonempty havg_sum
  refine ⟨bs k, Os k, ?_, hOs_card k, ?_, hbsC k, ?_⟩
  · exact Finset.Subset.trans (Finset.subset_biUnion_of_mem Os (Finset.mem_univ k))
      (hO_eq ▸ hO_sub)
  · have hsub := hOs_sub k
    simp only [R'', hbsC k, ↓reduceIte, R'] at hsub
    exact Finset.Subset.trans hsub Finset.inter_subset_left
  · refine le_trans hk (Finset.sum_le_sum fun b _ ↦ ?_)
    have hsub : R'' b ∩ Os k ⊆ R b ∩ Os k := by
      refine Finset.inter_subset_inter_right ?_
      by_cases hb : b ∈ C
      · simp [R'', hb]
      · simp [R'', hb, R']
    exact_mod_cast Finset.card_le_card hsub

/-- **Lemma 4.14** (`lem:sequence`) and **Lemma 4.7** (`lem:joint-set`):
Given `2 ≤ ℓ < L`, a set `R ⊆ 𝒜 × A_ℓ` with `|R| * Δ_ℓ ≥ |𝒜| * |A_ℓ|` (`eq:inductive-hypothesis1`),
and `Iprev` satisfying `Θ_{ℓ-1} ≤ |Iprev| ≤ (x_0 ⋯ x_{ℓ-1})(n_1 ⋯ n_{ℓ-2})`, there exist
sequences `bs : Fin x_ℓ → A_ℓ` and `As : (t : ℕ) → t ≤ x_ℓ → Finset 𝒜` satisfying all four
invariants of Lemma 4.14 (`lem:sequence`), and consequently a rectangular subset
`S_1 × S_2 ⊆ R` satisfying Lemma 4.7 (`lem:joint-set`). -/
theorem lem_sequence {α : Type*} [Fintype α] [DecidableEq α]
    {L B ℓ : ℕ} (hL : 3 ≤ L) (hB : 1 ≤ B) (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (hα : 0 < Fintype.card α)
    (Iprev : Finset (Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 2))))
    (hI_lo : paramTheta L B (ℓ - 1) ≤ Iprev.card)
    (hI_hi : Iprev.card ≤ (∏ j ∈ Finset.range ℓ, paramX L B j) *
      (∏ j ∈ Finset.Icc 1 (ℓ - 2), paramNStep L B j))
    (R : Finset (α × (Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 1)) →
      Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 1)))))
    (hR : Fintype.card α *
        Fintype.card (Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 1)) →
          Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 1))) ≤
      R.card * paramDelta L B ℓ) :
    let P := SeqCompParams.canonical L B (by omega) hB
    let β := Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1))
    let x := paramX L B ℓ
    let Δ := paramDelta L B ℓ
    let slice : β → Finset α := fun b ↦ Finset.univ.filter fun a ↦ (a, b) ∈ R
    ∃ (bs : Fin x → β) (As : Fin (x + 1) → Finset α),
      As 0 = Finset.univ ∧
      (∀ t : Fin x, As t.succ ⊆ As t.castSucc) ∧
      (∀ t : Fin x, ((As t.castSucc).card : ℝ) / (Δ : ℝ) ^ 2 ≤ (As t.succ).card) ∧
      (∀ t : Fin x, As t.succ ⊆ slice (bs t)) ∧
      (∀ t : Fin x, (paramNStep L B (ℓ - 1) / 8 ^ L) * Iprev.card ≤
        (fnImage P hℓ2 hℓL Iprev (bs t) \
          (Finset.univ.filter (fun s : Fin x ↦ s < t)).biUnion
            (fun s ↦ fnImage P hℓ2 hℓL Iprev (bs s))).card) ∧
      (∀ t : Fin (x + 1),
        (1 - 1 / (x : ℝ)) ^ t.val * (((As t).card : ℝ) * (Fintype.card β : ℝ) / (Δ : ℝ)) ≤
          ∑ b : β, ((slice b ∩ As t).card : ℝ)) := by
  classical
  dsimp only
  let P := SeqCompParams.canonical L B (by omega) hB
  let β := Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1))
  let x := paramX L B ℓ
  let Δ := paramDelta L B ℓ
  let slice : β → Finset α := fun b ↦ Finset.univ.filter fun a ↦ (a, b) ∈ R
  have hx2 : 2 ≤ x := by
    have hK := paramK_ge_64 (L := L) (B := B) (by omega) hB
    have h1 : paramK L B ≤ x := by
      change paramK L B ≤ paramX L B ℓ
      rw [paramX_eq]
      have hpow : 1 ≤ 8 ^ (L - ℓ - 1) := Nat.one_le_pow _ _ (by norm_num)
      exact le_trans (by simp) (Nat.pow_le_pow_right (paramK_pos (by omega) hB) hpow)
    omega
  have hΔ_pos : 0 < Δ := paramDelta_pos L B ℓ
  have h8x : 8 * x ≤ Δ := eight_mul_x_le_delta (by omega) hB hℓ2 (le_of_lt hℓL)
  have hB_pos : 0 < Fintype.card β := by
    have hNpos : 0 < P.N (ℓ - 1) := P.N_pos (ℓ - 1)
    simp only [β, Fintype.card_fun, Fintype.card_fin]
    exact pow_pos hNpos _
  -- Base sum identity: `∑ b, (slice b ∩ univ).card = R.card`
  have hbase_sum : (1 - 1 / (x : ℝ)) ^ 0 *
      (((Finset.univ : Finset α).card : ℝ) * (Fintype.card β : ℝ) / (Δ : ℝ)) ≤
      ∑ b : β, ((slice b ∩ Finset.univ).card : ℝ) := by
    simp only [pow_zero, one_mul, Finset.inter_univ, Finset.card_univ]
    have hsumR : ∑ b : β, (slice b).card = R.card := by
      have hbi : R = Finset.univ.biUnion fun b : β ↦ (slice b).image fun a ↦ (a, b) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq, slice, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨b, a, h, rfl, rfl⟩, fun ⟨_, _, h, ha, hb⟩ ↦ ha ▸ hb ▸ h⟩
      conv_rhs => rw [hbi]
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        exact (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1).symm
      · intro b₁ _ b₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩
        exact hne (Prod.mk.inj h).2.symm
    have hsumRr : (∑ b : β, ((slice b).card : ℝ)) = (R.card : ℝ) := by
      rw [← Nat.cast_sum, hsumR]
    rw [hsumRr, div_le_iff₀ (by exact_mod_cast hΔ_pos)]
    exact_mod_cast hR
  -- Inductively build partial sequences of length `k ≤ x`
  have hbuild : ∀ k : ℕ, k ≤ x →
      ∃ (bs : Fin k → β) (As : Fin (k + 1) → Finset α),
        As 0 = Finset.univ ∧
        (∀ t : Fin k, As t.succ ⊆ As t.castSucc) ∧
        (∀ t : Fin k, ((As t.castSucc).card : ℝ) / (Δ : ℝ) ^ 2 ≤ (As t.succ).card) ∧
        (∀ t : Fin k, As t.succ ⊆ slice (bs t)) ∧
        (∀ t : Fin k, (paramNStep L B (ℓ - 1) / 8 ^ L) * Iprev.card ≤
          (fnImage P hℓ2 hℓL Iprev (bs t) \
            (Finset.univ.filter (fun s : Fin k ↦ s < t)).biUnion
              (fun s ↦ fnImage P hℓ2 hℓL Iprev (bs s))).card) ∧
        (∀ t : Fin (k + 1),
          (1 - 1 / (x : ℝ)) ^ t.val * (((As t).card : ℝ) * (Fintype.card β : ℝ) / (Δ : ℝ)) ≤
            ∑ b : β, ((slice b ∩ As t).card : ℝ)) ∧
        (∀ t : Fin (k + 1), 0 < (As t).card) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨Fin.elim0, fun _ ↦ Finset.univ, rfl,
        fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t,
        fun t ↦ ?_, fun _ ↦ by simpa using hα⟩
      have ht0 : t = 0 := Fin.eq_zero t
      subst ht0
      exact hbase_sum
    | succ k ih =>
      obtain ⟨bs, As, hA0, hAsub, hAcard, hAslice, hInew, hAsum, hApos⟩ := ih (by omega)
      set J : Finset (Fin (P.N (ℓ - 1))) :=
        Finset.univ.biUnion fun s : Fin k ↦ fnImage P hℓ2 hℓL Iprev (bs s)
      have hJcard : J.card ≤ k * paramNStep L B (ℓ - 1) * Iprev.card := by
        calc J.card ≤ ∑ s : Fin k, (fnImage P hℓ2 hℓL Iprev (bs s)).card := Finset.card_biUnion_le
          _ ≤ ∑ _s : Fin k, (paramNStep L B (ℓ - 1) * Iprev.card) := by
              refine Finset.sum_le_sum fun s _ ↦ ?_
              unfold fnImage
              calc ((Iprev ×ˢ Finset.univ).image _).card
                  ≤ (Iprev ×ˢ (Finset.univ : Finset (Fin (P.nStep ⟨ℓ - 2, by omega⟩)))).card :=
                    Finset.card_image_le
                _ = Iprev.card * P.nStep ⟨ℓ - 2, by omega⟩ := by simp
                _ = paramNStep L B (ℓ - 1) * Iprev.card := by
                    dsimp only [P]
                    rw [SeqCompParams.canonical_nStep, mul_comm]
                    congr 2; dsimp only; omega
          _ = k * paramNStep L B (ℓ - 1) * Iprev.card := by simp [mul_assoc]
      set C : Finset β := Finset.univ.filter fun b : β ↦
        (fnImage P hℓ2 hℓL Iprev b \ J).card < (paramNStep L B (ℓ - 1) / 8 ^ L) * Iprev.card
      have hC := lem_size_c hL hB hℓ2 hℓL Iprev hI_lo hI_hi J k (by omega) hJcard
      obtain ⟨bNext, Anext, hsub_n, hcard_n, hslice_n, hbNextC, hsum_n⟩ :=
        greedy_slice_step slice (As (Fin.last k)) C x Δ k hx2 (by omega) hΔ_pos h8x
          (hApos (Fin.last k)) hB_pos hC (by simpa using hAsum (Fin.last k))
      have hAnext_pos : 0 < Anext.card := by
        have h1 : (0 : ℝ) < ((As (Fin.last k)).card : ℝ) / (Δ : ℝ) ^ 2 :=
          div_pos (by exact_mod_cast hApos (Fin.last k)) (sq_pos_of_pos (by exact_mod_cast hΔ_pos))
        have h2 : (0 : ℝ) < (Anext.card : ℝ) := lt_of_lt_of_le h1 hcard_n
        exact_mod_cast h2
      let bs' : Fin (k + 1) → β := Fin.snoc (α := fun _ ↦ β) bs bNext
      let As' : Fin (k + 2) → Finset α := Fin.snoc (α := fun _ ↦ Finset α) As Anext
      refine ⟨bs', As', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change As' (0 : Fin (k + 1)).castSucc = Finset.univ
        simp only [As', Fin.snoc_castSucc]; exact hA0
      · intro t
        refine Fin.lastCases ?_ (fun i ↦ ?_) t
        · simp only [As', Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
          exact hsub_n
        · simp only [As', Fin.succ_castSucc, Fin.snoc_castSucc]
          exact hAsub i
      · intro t
        refine Fin.lastCases ?_ (fun i ↦ ?_) t
        · simp only [As', Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
          exact hcard_n
        · simp only [As', Fin.succ_castSucc, Fin.snoc_castSucc]
          exact hAcard i
      · intro t
        refine Fin.lastCases ?_ (fun i ↦ ?_) t
        · simp only [As', bs', Fin.succ_last, Fin.snoc_last]
          exact hslice_n
        · simp only [As', bs', Fin.succ_castSucc, Fin.snoc_castSucc]
          exact hAslice i
      · intro t
        refine Fin.lastCases ?_ (fun i ↦ ?_) t
        · simp only [bs', Fin.snoc_last]
          have hfilt : (Finset.univ.filter (fun s : Fin (k + 1) ↦ s < Fin.last k)).biUnion
              (fun s ↦ fnImage P hℓ2 hℓL Iprev (bs' s)) = J := by
            ext u
            simp only [J, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨s, hs, hu⟩
              have hslt : s.val < k := by rw [Fin.lt_def] at hs; simpa using hs
              refine ⟨⟨s.val, hslt⟩, ?_⟩
              have hseq : s = (⟨s.val, hslt⟩ : Fin k).castSucc := by ext; rfl
              rw [hseq] at hu
              simpa only [bs', Fin.snoc_castSucc] using hu
            · rintro ⟨s, hu⟩
              refine ⟨s.castSucc, Fin.castSucc_lt_last s, ?_⟩
              simpa only [bs', Fin.snoc_castSucc] using hu
          rw [hfilt]
          have hnot : ¬ (fnImage P hℓ2 hℓL Iprev bNext \ J).card <
              (paramNStep L B (ℓ - 1) / 8 ^ L) * Iprev.card := by
            intro hlt; exact hbNextC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          exact not_lt.mp hnot
        · simp only [bs', Fin.snoc_castSucc]
          have hfilt : (Finset.univ.filter (fun s : Fin (k + 1) ↦ s < i.castSucc)).biUnion
              (fun s ↦ fnImage P hℓ2 hℓL Iprev (bs' s)) =
              (Finset.univ.filter (fun s : Fin k ↦ s < i)).biUnion
                (fun s ↦ fnImage P hℓ2 hℓL Iprev (bs s)) := by
            ext u
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨s, hs, hu⟩
              have hslt : s.val < i.val := by rw [Fin.lt_def] at hs; simpa using hs
              have hsk : s.val < k := lt_trans hslt i.isLt
              refine ⟨⟨s.val, hsk⟩, Fin.lt_def.mpr hslt, ?_⟩
              have hseq : s = (⟨s.val, hsk⟩ : Fin k).castSucc := by ext; rfl
              rw [hseq] at hu
              simpa only [bs', Fin.snoc_castSucc] using hu
            · rintro ⟨s, hs, hu⟩
              refine ⟨s.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hs, ?_⟩
              simpa only [bs', Fin.snoc_castSucc] using hu
          rw [hfilt]
          exact hInew i
      · intro t
        refine Fin.lastCases ?_ (fun i ↦ ?_) t
        · simp only [As', Fin.snoc_last, Fin.val_last]
          exact hsum_n
        · simp only [As', Fin.snoc_castSucc, Fin.val_castSucc]
          exact hAsum i
      · intro t
        refine Fin.lastCases ?_ (fun i ↦ ?_) t
        · simpa [As'] using hAnext_pos
        · simpa [As'] using hApos i
  obtain ⟨bs, As, hA0, hAsub, hAcard, hAslice, hInew, hAsum, _⟩ := hbuild x le_rfl
  exact ⟨bs, As, hA0, hAsub, hAcard, hAslice, hInew, hAsum⟩

/-- **Lemma 4.7** (`lem:joint-set`): Given `2 ≤ ℓ < L`, `R ⊆ 𝒜 × A_ℓ` with
`|R| * Δ_ℓ ≥ |𝒜| * |A_ℓ|`, and `Iprev` with `Θ_{ℓ-1} ≤ |Iprev| ≤ (x_0 ⋯ x_{ℓ-1})(n_1 ⋯ n_{ℓ-2})`,
there exist `S₁ ⊆ 𝒜` and `S₂ ⊆ A_ℓ` such that `S₁ ×ˢ S₂ ⊆ R`,
`|𝒜| ≤ |S₁| * Δ_ℓ^(2 * x_ℓ)`, `|S₂| = x_ℓ`, and
`Θ_ℓ ≤ (S₂.biUnion (fnImage P hℓ2 hℓL Iprev)).card`. -/
theorem lem_joint_set {α : Type*} [Fintype α]
    {L B ℓ : ℕ} (hL : 3 ≤ L) (hB : 1 ≤ B) (hℓ2 : 2 ≤ ℓ) (hℓL : ℓ < L)
    (hα : 0 < Fintype.card α)
    (Iprev : Finset (Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 2))))
    (hI_lo : paramTheta L B (ℓ - 1) ≤ Iprev.card)
    (hI_hi : Iprev.card ≤ (∏ j ∈ Finset.range ℓ, paramX L B j) *
      (∏ j ∈ Finset.Icc 1 (ℓ - 2), paramNStep L B j))
    (R : Finset (α × (Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 1)) →
      Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 1)))))
    (hR : Fintype.card α *
        Fintype.card (Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 1)) →
          Fin ((SeqCompParams.canonical L B (by omega) hB).N (ℓ - 1))) ≤
      R.card * paramDelta L B ℓ) :
    let P := SeqCompParams.canonical L B (by omega) hB
    let β := Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1))
    ∃ (S₁ : Finset α) (S₂ : Finset β),
      S₁ ×ˢ S₂ ⊆ R ∧
      Fintype.card α ≤ S₁.card * (paramDelta L B ℓ) ^ (2 * paramX L B ℓ) ∧
      S₂.card = paramX L B ℓ ∧
      paramTheta L B ℓ ≤ (S₂.biUnion fun b ↦ fnImage P hℓ2 hℓL Iprev b).card := by
  classical
  dsimp only
  let P := SeqCompParams.canonical L B (by omega) hB
  let β := Fin (P.N (ℓ - 1)) → Fin (P.N (ℓ - 1))
  let x := paramX L B ℓ
  let Δ := paramDelta L B ℓ
  obtain ⟨bs, As, hA0, hAsub, hAcard, hAslice, hInew, _⟩ :=
    lem_sequence hL hB hℓ2 hℓL hα Iprev hI_lo hI_hi R hR
  refine ⟨As (Fin.last x), Finset.univ.image bs, ?_, ?_, ?_, ?_⟩
  · -- Product subset `S₁ × S₂ ⊆ R`
    intro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb
    -- Show `As (Fin.last x) ⊆ As t.succ`
    have hmono : ∀ (i j : Fin (x + 1)), i ≤ j → As j ⊆ As i := by
      intro i j hij
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
      induction d generalizing j with
      | zero =>
        have : i = j := Fin.ext (by omega)
        subst this; exact Finset.Subset.refl _
      | succ d ih =>
        have hj' : i.val + d < x + 1 := by omega
        have hstep := hAsub ⟨i.val + d, by omega⟩
        have hj_eq : j = (⟨i.val + d, by omega⟩ : Fin x).succ := Fin.ext (by simp; omega)
        rw [hj_eq]
        exact Finset.Subset.trans hstep (ih ⟨i.val + d, hj'⟩ (by simp [Fin.le_def]) rfl)
    have ha_t : a ∈ As t.succ := hmono t.succ (Fin.last x) (Fin.le_last _) ha
    exact (Finset.mem_filter.mp (hAslice t ha_t)).2
  · -- Size bound `|α| ≤ |As (last x)| * Δ^(2*x)`
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast paramDelta_pos L B ℓ
    have hprod : ∀ k : ℕ, (hk : k ≤ x) →
        (Fintype.card α : ℝ) ≤ ((As ⟨k, by omega⟩).card : ℝ) * ((Δ : ℝ) ^ 2) ^ k := by
      intro k hk
      induction k with
      | zero =>
        simp only [pow_zero, mul_one]
        change (Fintype.card α : ℝ) ≤ ((As 0).card : ℝ)
        rw [hA0, Finset.card_univ]
      | succ k ih =>
        have h1 := ih (by omega)
        have h2 := hAcard ⟨k, hk⟩
        have h2' : ((As ⟨k, by omega⟩).card : ℝ) ≤
            ((As ⟨k + 1, by omega⟩).card : ℝ) * (Δ : ℝ) ^ 2 := by
          have hdiv := h2
          rw [div_le_iff₀ (sq_pos_of_pos hΔ_pos)] at hdiv
          exact hdiv
        calc (Fintype.card α : ℝ)
            ≤ ((As ⟨k, by omega⟩).card : ℝ) * ((Δ : ℝ) ^ 2) ^ k := h1
          _ ≤ (((As ⟨k + 1, by omega⟩).card : ℝ) * (Δ : ℝ) ^ 2) * ((Δ : ℝ) ^ 2) ^ k :=
              mul_le_mul_of_nonneg_right h2' (by positivity)
          _ = ((As ⟨k + 1, by omega⟩).card : ℝ) * ((Δ : ℝ) ^ 2) ^ (k + 1) := by
              rw [pow_succ]; ring
    have hfinal := hprod x le_rfl
    have hrw : ((Δ : ℝ) ^ 2) ^ x = ((Δ ^ (2 * x) : ℕ) : ℝ) := by
      rw [← pow_mul]; push_cast; rfl
    rw [hrw] at hfinal
    exact_mod_cast hfinal
  · -- `|S₂| = x` (because `bs` is injective!)
    have hr_pos : 0 < (paramNStep L B (ℓ - 1) / 8 ^ L) * Iprev.card := by
      have hθpos := paramTheta_pos (L := L) (B := B) (ℓ := ℓ - 1) (by omega) hB (by omega)
      have hIpos : 0 < Iprev.card := lt_of_lt_of_le hθpos hI_lo
      have hd := eight_pow_L_dvd_paramNStep (L := L) (B := B) (ℓ := ℓ - 1) (by omega) (by omega)
      have hnpos := paramNStep_pos (L := L) (B := B) (by omega) hB (ℓ - 1)
      have hdivpos : 0 < paramNStep L B (ℓ - 1) / 8 ^ L := by
        have hmul := Nat.div_mul_cancel hd
        rcases Nat.eq_zero_or_pos (paramNStep L B (ℓ - 1) / 8 ^ L) with h0 | hp
        · rw [h0, zero_mul] at hmul; omega
        · exact hp
      exact Nat.mul_pos hdivpos hIpos
    have hlt_absurd : ∀ {s t : Fin x}, s < t → bs s = bs t → False := by
      intro s t hlt hst
      have hnew := hInew t
      have hsub : fnImage P hℓ2 hℓL Iprev (bs t) ⊆
          (Finset.univ.filter (fun u : Fin x ↦ u < t)).biUnion
            (fun u ↦ fnImage P hℓ2 hℓL Iprev (bs u)) := by
        rw [← hst]
        exact Finset.subset_biUnion_of_mem (fun u ↦ fnImage P hℓ2 hℓL Iprev (bs u))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty] at hnew
      omega
    have hinj : Function.Injective bs := by
      intro s t hst
      rcases lt_trichotomy s t with hlt | rfl | hgt
      · exact False.elim (hlt_absurd hlt hst)
      · rfl
      · exact False.elim (hlt_absurd hgt hst.symm)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · -- Cover size `≥ Θ_ℓ`
    let r := (paramNStep L B (ℓ - 1) / 8 ^ L) * Iprev.card
    have hcov_k : ∀ k : ℕ, k ≤ x →
        k * r ≤ ((Finset.univ.filter fun s : Fin x ↦ s.val < k).biUnion
          fun s ↦ fnImage P hℓ2 hℓL Iprev (bs s)).card := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.univ.filter (fun s : Fin x ↦ s.val < k + 1) =
            insert ⟨k, hk⟩ (Finset.univ.filter fun s : Fin x ↦ s.val < k) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hsplit, Finset.biUnion_insert]
        set prev := (Finset.univ.filter fun s : Fin x ↦ s.val < k).biUnion
          fun s ↦ fnImage P hℓ2 hℓL Iprev (bs s)
        have hunion : fnImage P hℓ2 hℓL Iprev (bs ⟨k, hk⟩) ∪ prev =
            prev ∪ (fnImage P hℓ2 hℓL Iprev (bs ⟨k, hk⟩) \ prev) := by
          ext u; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
        rw [hunion, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
        have hlt_eq : Finset.univ.filter (fun s : Fin x ↦ s.val < k) =
            Finset.univ.filter (fun s : Fin x ↦ s < (⟨k, hk⟩ : Fin x)) := by
          ext s; simp [Fin.lt_def]
        have h1 : k * r ≤ prev.card := ih (by omega)
        have h2 : r ≤ (fnImage P hℓ2 hℓL Iprev (bs ⟨k, hk⟩) \ prev).card := by
          simpa only [prev, hlt_eq] using hInew ⟨k, hk⟩
        rw [Nat.succ_mul]
        exact Nat.add_le_add h1 h2
    have hfull : x * r ≤
        ((Finset.univ.image bs).biUnion fun b ↦ fnImage P hℓ2 hℓL Iprev b).card := by
      have heq : (Finset.univ.image bs).biUnion (fun b ↦ fnImage P hℓ2 hℓL Iprev b) =
          (Finset.univ.filter fun s : Fin x ↦ s.val < x).biUnion
            (fun s ↦ fnImage P hℓ2 hℓL Iprev (bs s)) := by
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_filter, Fin.isLt]
        exact ⟨fun ⟨_, ⟨s, rfl⟩, hu⟩ ↦ ⟨s, hu⟩, fun ⟨s, hu⟩ ↦ ⟨bs s, ⟨s, rfl⟩, hu⟩⟩
      rw [heq]
      exact hcov_k x le_rfl
    -- Compare `paramTheta L B ℓ` with `x * r`
    have hθ_le : paramTheta L B ℓ ≤ x * r := by
      have hpos8 : 0 < 8 ^ L := pow_pos (by norm_num) L
      apply Nat.le_of_mul_le_mul_right _ hpos8
      have hsucc := paramTheta_succ (L := L) (B := B) (ℓ := ℓ - 1) (by omega) (by omega)
      have hsub : ℓ - 1 + 1 = ℓ := by omega
      rw [hsub] at hsucc
      rw [hsucc]
      have hd := eight_pow_L_dvd_paramNStep (L := L) (B := B) (ℓ := ℓ - 1) (by omega) (by omega)
      calc paramTheta L B (ℓ - 1) * x * paramNStep L B (ℓ - 1)
          ≤ Iprev.card * x * paramNStep L B (ℓ - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hI_lo)
        _ = x * ((paramNStep L B (ℓ - 1) / 8 ^ L) * Iprev.card) * 8 ^ L := by
            have hmul := Nat.div_mul_cancel hd
            calc Iprev.card * x * paramNStep L B (ℓ - 1)
                = Iprev.card * x * (paramNStep L B (ℓ - 1) / 8 ^ L * 8 ^ L) := by rw [hmul]
              _ = x * ((paramNStep L B (ℓ - 1) / 8 ^ L) * Iprev.card) * 8 ^ L := by ring
    exact le_trans hθ_le hfull

end Papers.arxiv_2412_02975
end
