module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Titov, "Variants of Solovay
   reducibility", arXiv:2410.15563, https://arxiv.org/abs/2410.15563v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15563.QTranslation
public import Papers.arxiv_2410_15563.RDefs

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import TauCeti.Computability.RE

/-!
# Main Construction Step 1: Domain Enumeration, Threshold `b`, and Half-Monotone `g̃`

This module formalizes the initial Section 3 setup and Claim 1 of Ivan Titov's preprint
*Variants of Solovay reducibility* (`arXiv:2410.15563v1`) under standard Lean axioms:

- **Computable injective enumeration of `dom(g)`**: `IsSolovayDomEnum`, `exists_isSolovayDomEnum`,
  `gAtIdx`, `gAtIdx_mem`, and `computable_gAtIdx`.
- **Maximal domain threshold `b` and upper convergence**: `maxDomThreshold`,
  `le_maxDomThreshold_of_isQTranslationFun`, `maxDomThreshold_le_one`,
  `dom_of_lt_maxDomThreshold`, `maxDomThreshold_eq_one_of_total`, and `exists_mem_domEnum_gt_lt`
  (when $\beta$ is not left-c.e. or $\beta < b$, points of $\mathrm{dom}(g)$ accumulate on
  $\beta$ from above).
- **Half-monotone rational translation function $\tilde{g}$ (Claim 1)**: `QPrefixIndices`,
  `gTildeAtIdx`, `gTildeAtIdx_solovay_bound`, `gTildeAtIdx_halfMono`, `gTildeOnQ`,
  `gTildeOnQ_dom_iff`, `gTildeOnQ_apply_eq`, and `gTildeOnQ_solovayReducibleVia`.

## Main declarations

- `Papers.arxiv_2410_15563.IsSolovayDomEnum`,
  `Papers.arxiv_2410_15563.exists_isSolovayDomEnum`,
  `Papers.arxiv_2410_15563.gAtIdx`,
  `Papers.arxiv_2410_15563.gAtIdx_mem`,
  `Papers.arxiv_2410_15563.computable_gAtIdx`.
- `Papers.arxiv_2410_15563.maxDomThreshold`,
  `Papers.arxiv_2410_15563.le_maxDomThreshold_of_isQTranslationFun`,
  `Papers.arxiv_2410_15563.maxDomThreshold_le_one`,
  `Papers.arxiv_2410_15563.dom_of_lt_maxDomThreshold`,
  `Papers.arxiv_2410_15563.maxDomThreshold_eq_one_of_total`,
  `Papers.arxiv_2410_15563.exists_mem_domEnum_gt_lt`.
- `Papers.arxiv_2410_15563.QPrefixIndices`,
  `Papers.arxiv_2410_15563.gTildeAtIdx`,
  `Papers.arxiv_2410_15563.computable_gTildeAtIdx`,
  `Papers.arxiv_2410_15563.gTildeAtIdx_solovay_bound`,
  `Papers.arxiv_2410_15563.gTildeAtIdx_halfMono`,
  `Papers.arxiv_2410_15563.gTildeOnQ`,
  `Papers.arxiv_2410_15563.gTildeOnQ_dom_iff`,
  `Papers.arxiv_2410_15563.gTildeOnQ_apply_eq`,
  `Papers.arxiv_2410_15563.gTildeOnQ_solovayReducibleVia`.

## Source correspondence

- `Artikel.tex` (`arXiv:2410.15563v1`, Section 3):
  - Maximal domain threshold (`(20)`, `\eqref{eq:define-b}`): `maxDomThreshold`,
    `le_maxDomThreshold_of_isQTranslationFun`, `maxDomThreshold_le_one`,
    `dom_of_lt_maxDomThreshold`, `maxDomThreshold_eq_one_of_total`.
  - Enumeration of $\mathrm{dom}(g)$ and accumulation above $\beta$: `IsSolovayDomEnum`,
    `exists_isSolovayDomEnum`, `exists_mem_domEnum_gt_lt`.
  - Claim `\label{first-claim}` (`(21)`--`(23)`, `\eqref{eq:g-Tilde-g-domains-coincide}`--
    `\eqref{eq:Tilde-g-is-half-monotone}`): `QPrefixIndices`, `gTildeAtIdx`, `gTildeOnQ`,
    `gTildeOnQ_dom_iff`, `gTildeAtIdx_solovay_bound`, `gTildeAtIdx_halfMono`,
    `gTildeOnQ_solovayReducibleVia`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2410_15563

open Computability

/-! ### Private computability and list-fold helpers -/

section Step1Helpers

private abbrev encodeRat (q : ℚ) : ℕ :=
  @Encodable.encode ℚ Primcodable.toEncodable q

private lemma ofNat_encodeRat (q : ℚ) : Denumerable.ofNat ℚ (encodeRat q) = q :=
  Denumerable.ofNat_encode q

private lemma ioo_mem_nhdsWithin_Iio_step1 {a b : ℝ} (h : a < b) :
    Set.Ioo a b ∈ nhdsWithin b (Set.Iio b) := by
  rw [show Set.Ioo a b = Set.Iio b ∩ Set.Ioi a by ext x; exact and_comm]
  exact inter_mem_nhdsWithin (Set.Iio b) (Ioi_mem_nhds h)

private lemma mem_rfind_bool_iff {p : ℕ → Bool} {n : ℕ} :
    n ∈ Nat.rfind (fun k ↦ Part.some (p k)) ↔ p n = true ∧ ∀ m < n, p m = false := by
  rw [Nat.mem_rfind (p := fun k ↦ Part.some (p k))]
  simp only [Part.mem_some_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun m hm ↦ (h2 hm).symm⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun {m} hm ↦ (h2 m hm).symm⟩⟩

private lemma computable_ratLeBool : Computable₂ (fun p q : ℚ ↦ decide (p ≤ q)) := by
  obtain ⟨b, hb_comp, hb_eq⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
  exact Computable₂.mk (hb_comp.of_eq fun p ↦ by simp [congrFun hb_eq p])

private lemma computable_ratLtBool : Computable₂ (fun p q : ℚ ↦ decide (p < q)) := by
  obtain ⟨b, hb_comp, hb_eq⟩ := ComputablePred.computable_iff.mp computablePred_rat_lt
  exact Computable₂.mk (hb_comp.of_eq fun p ↦ by simp [congrFun hb_eq p])

private lemma computable_ratEqBool : Computable₂ (fun p q : ℚ ↦ decide (p = q)) :=
  Computable₂.mk <| (Primrec.eq.decide.to_comp.comp
    (Computable.encode.comp Computable.fst)
    (Computable.encode.comp Computable.snd)).of_eq fun p ↦ by
      simp [Encodable.encode_inj]

private lemma computable_ratMax : Computable₂ (Max.max : ℚ → ℚ → ℚ) := by
  refine Computable₂.mk <| (Computable.cond
    (computable_ratLeBool.comp Computable.fst Computable.snd)
    Computable.snd Computable.fst).of_eq fun p ↦ ?_
  by_cases h : p.1 ≤ p.2 <;> simp [h, le_of_not_ge]

private lemma foldl_max_spec {α : Type*} [LinearOrder α] (f : ℕ → α) (L : List ℕ) (init : α) :
    init ≤ L.foldl (fun acc m ↦ Max.max acc (f m)) init ∧
    (∀ m ∈ L, f m ≤ L.foldl (fun acc m ↦ Max.max acc (f m)) init) ∧
    (L.foldl (fun acc m ↦ Max.max acc (f m)) init = init ∨
      ∃ m ∈ L, L.foldl (fun acc m ↦ Max.max acc (f m)) init = f m) := by
  induction L generalizing init with
  | nil => exact ⟨le_rfl, fun _ hm ↦ by simp at hm, Or.inl rfl⟩
  | cons a L ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨hinit, hmem, hor⟩ := ih (Max.max init (f a))
    refine ⟨(le_max_left _ _).trans hinit, ?_, ?_⟩
    · rintro m (rfl | hm)
      · exact (le_max_right _ _).trans hinit
      · exact hmem m hm
    · rcases hor with heq | ⟨m, hm, heq⟩
      · rcases le_total init (f a) with hle | hle
        · exact Or.inr ⟨a, Or.inl rfl, heq.trans (max_eq_right hle)⟩
        · exact Or.inl (heq.trans (max_eq_left hle))
      · exact Or.inr ⟨m, Or.inr hm, heq⟩

private lemma foldl_max_le_of_subset {α : Type*} [LinearOrder α] (f : ℕ → α)
    {L₁ L₂ : List ℕ} (hsub : ∀ m ∈ L₁, m ∈ L₂) {init₁ init₂ : α}
    (hinit_mem : ∃ k ∈ L₂, init₁ ≤ f k) :
    L₁.foldl (fun acc m ↦ Max.max acc (f m)) init₁ ≤
      L₂.foldl (fun acc m ↦ Max.max acc (f m)) init₂ := by
  obtain ⟨_, _, hor₁⟩ := foldl_max_spec f L₁ init₁
  obtain ⟨_, hmem₂, _⟩ := foldl_max_spec f L₂ init₂
  rcases hor₁ with heq | ⟨m, hm, heq⟩
  · obtain ⟨k, hk, hle⟩ := hinit_mem
    rw [heq]; exact hle.trans (hmem₂ k hk)
  · rw [heq]; exact hmem₂ m (hsub m hm)

private lemma isQTranslationFun_le_one {g : ℚ →. ℚ} {α β : ℝ}
    (hg : IsQTranslationFun g β α) : β ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨p, hp_lo, hp_hi⟩ := exists_rat_btwn hgt
  have hp0 : 0 ≤ p := Rat.cast_nonneg.mp (zero_le_one.trans hp_lo.le)
  obtain ⟨r, hr, _⟩ := hg.exists_mem_lt ⟨hp0, hp_hi⟩
  have hp_lt_one : (p : ℝ) < 1 := by exact_mod_cast (hg.dom_bounds hr).2
  linarith

end Step1Helpers

/-! ### Computable injective enumeration of `dom(g)` -/

section DomainEnumeration

/-- A sequence `q : ℕ → ℚ` is a Solovay domain enumeration for `g : ℚ →. ℚ` if `q` is computable,
injective, starts at `q 0 = 0`, and has range equal to `{r : ℚ | (g r).Dom}`. -/
def IsSolovayDomEnum (g : ℚ →. ℚ) (q : ℕ → ℚ) : Prop :=
  Computable q ∧ Function.Injective q ∧ q 0 = 0 ∧ ∀ r : ℚ, (g r).Dom ↔ ∃ n : ℕ, q n = r

/-- Definitional equality for `IsSolovayDomEnum`. -/
theorem isSolovayDomEnum_def (g : ℚ →. ℚ) (q : ℕ → ℚ) : IsSolovayDomEnum g q =
    (Computable q ∧ Function.Injective q ∧ q 0 = 0 ∧ ∀ r : ℚ, (g r).Dom ↔ ∃ n : ℕ, q n = r) :=
  rfl

/-- Unfolding equivalence for `IsSolovayDomEnum`. -/
@[simp, grind =]
theorem isSolovayDomEnum_iff {g : ℚ →. ℚ} {q : ℕ → ℚ} : IsSolovayDomEnum g q ↔
    Computable q ∧ Function.Injective q ∧ q 0 = 0 ∧ ∀ r : ℚ, (g r).Dom ↔ ∃ n : ℕ, q n = r :=
  Iff.rfl

/-- A Solovay domain enumeration is computable. -/
theorem IsSolovayDomEnum.computable {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) : Computable q := hq.1

/-- A Solovay domain enumeration is injective. -/
theorem IsSolovayDomEnum.injective {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) : Function.Injective q := hq.2.1

/-- A Solovay domain enumeration satisfies `q 0 = 0`. -/
theorem IsSolovayDomEnum.zero {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) : q 0 = 0 := hq.2.2.1

/-- Membership in `dom(g)` is equivalent to appearing in the Solovay domain enumeration `q`. -/
theorem IsSolovayDomEnum.dom_iff {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) (r : ℚ) : (g r).Dom ↔ ∃ n : ℕ, q n = r := hq.2.2.2 r

/-- Every term `q n` of a Solovay domain enumeration belongs to `dom(g)`. -/
theorem IsSolovayDomEnum.dom {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) (n : ℕ) : (g (q n)).Dom :=
  (hq.dom_iff (q n)).mpr ⟨n, rfl⟩

/-- Every $\mathbb{Q}$-translation function $g$ from $\beta > 0$ to $\alpha$ admits a computable
injective enumeration $q : \mathbb{N} \to \mathbb{Q}$ of $\mathrm{dom}(g)$ with $q_0 = 0$. -/
theorem exists_isSolovayDomEnum {g : ℚ →. ℚ} {α β : ℝ} (hβ : 0 < β)
    (hg : IsQTranslationFun g β α) :
    ∃ q : ℕ → ℚ, IsSolovayDomEnum g q := by
  let A : Set ℕ := {k : ℕ | (g (Denumerable.ofNat ℚ k)).Dom ∧ Denumerable.ofNat ℚ k ≠ 0}
  let gNonZero : ℕ →. ℚ := fun k ↦
    cond (decide (Denumerable.ofNat ℚ k = 0)) Part.none (g (Denumerable.ofNat ℚ k))
  have hzero_comp : Computable fun k : ℕ ↦ decide (Denumerable.ofNat ℚ k = 0) :=
    computable_ratEqBool.comp ((Computable.ofNat ℚ).comp Computable.id) (Computable.const 0)
  have hgNonZero_part : Partrec gNonZero :=
    Partrec.cond hzero_comp Partrec.none (hg.1.comp (Computable.ofNat ℚ))
  have hA_re : REPred (· ∈ A) := hgNonZero_part.dom_re.of_eq fun k ↦ by
    change (cond (decide (Denumerable.ofNat ℚ k = 0)) Part.none
      (g (Denumerable.ofNat ℚ k))).Dom ↔
      (g (Denumerable.ofNat ℚ k)).Dom ∧ Denumerable.ofNat ℚ k ≠ 0
    by_cases h0 : Denumerable.ofNat ℚ k = 0 <;>
      simp only [h0, decide_true, decide_false, Bool.cond_true, Bool.cond_false,
        Part.not_none_dom, ne_eq, not_true_eq_false, not_false_eq_true, and_false, and_true]
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := exists_rat_btwn hβ
  have hA_inf : A.Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun m : ℕ ↦ encodeRat (r₀ / ((m : ℚ) + 1))) ?_ ?_
    · intro m n hmn
      have h := congrArg (Denumerable.ofNat ℚ) hmn
      rw [ofNat_encodeRat, ofNat_encodeRat] at h
      have hr₀_ne : r₀ ≠ 0 := ne_of_gt (Rat.cast_pos (K := ℝ).mp hr₀_pos)
      have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
      have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      rw [div_eq_div_iff hm1 hn1] at h
      exact Nat.cast_injective (by linarith [mul_left_cancel₀ hr₀_ne h] : (m : ℚ) = (n : ℚ))
    · intro m
      change (g (Denumerable.ofNat ℚ (encodeRat (r₀ / ((m : ℚ) + 1))))).Dom ∧
        Denumerable.ofNat ℚ (encodeRat (r₀ / ((m : ℚ) + 1))) ≠ 0
      rw [ofNat_encodeRat]
      have hr₀_rat : (0 : ℚ) < r₀ := Rat.cast_pos (K := ℝ).mp hr₀_pos
      have hm_pos : (0 : ℚ) < (m : ℚ) + 1 := by positivity
      have hdiv_pos : (0 : ℚ) < r₀ / ((m : ℚ) + 1) := div_pos hr₀_rat hm_pos
      have hdiv_le : r₀ / ((m : ℚ) + 1) ≤ r₀ :=
        div_le_self hr₀_rat.le (by linarith [(Nat.cast_nonneg m : (0 : ℚ) ≤ m)])
      have hcut : r₀ / ((m : ℚ) + 1) ∈ leftCut β :=
        ⟨hdiv_pos.le, (Rat.cast_le (K := ℝ).mpr hdiv_le).trans_lt hr₀_lt⟩
      exact ⟨(hg.exists_mem_lt hcut).choose_spec.1.fst, ne_of_gt hdiv_pos⟩
  obtain ⟨e, he_comp, he_inj, he_range⟩ :=
    exists_computable_injective_range_of_rePred_infinite hA_re hA_inf
  let q : ℕ → ℚ := fun n ↦ Nat.casesOn n 0 fun m ↦ Denumerable.ofNat ℚ (e m)
  have hq_comp : Computable q :=
    Computable.nat_casesOn Computable.id (Computable.const 0)
      (((Computable.ofNat ℚ).comp he_comp).comp Computable.snd).to₂
  have hq_inj : Function.Injective q := by
    intro m n hmn
    cases m with
    | zero =>
      cases n with
      | zero => rfl
      | succ k =>
        have hkA : e k ∈ A := he_range ▸ ⟨k, rfl⟩
        exact absurd hmn.symm hkA.2
    | succ j =>
      cases n with
      | zero =>
        have hjA : e j ∈ A := he_range ▸ ⟨j, rfl⟩
        exact absurd hmn hjA.2
      | succ k =>
        have h := congrArg (@Encodable.encode ℚ Denumerable.toEncodable) hmn
        dsimp only [q] at h
        rw [Denumerable.encode_ofNat, Denumerable.encode_ofNat] at h
        exact congrArg Nat.succ (he_inj h)
  have h0_dom : (g 0).Dom :=
    (hg.exists_mem_lt ⟨le_rfl, by simpa using hβ⟩).choose_spec.1.fst
  refine ⟨q, hq_comp, hq_inj, rfl, fun r ↦ ?_⟩
  constructor
  · intro hr
    by_cases hr0 : r = 0
    · exact ⟨0, hr0.symm⟩
    · have hrA : encodeRat r ∈ A := by
        change (g (Denumerable.ofNat ℚ (encodeRat r))).Dom ∧
          Denumerable.ofNat ℚ (encodeRat r) ≠ 0
        rw [ofNat_encodeRat]; exact ⟨hr, hr0⟩
      obtain ⟨k, hk⟩ := he_range.symm ▸ hrA
      exact ⟨k + 1, by dsimp only [q]; rw [hk, ofNat_encodeRat]⟩
  · rintro ⟨n, rfl⟩
    cases n with
    | zero => exact h0_dom
    | succ k => exact (he_range ▸ ⟨k, rfl⟩ : e k ∈ A).1

/-- Rational value of `g` at the `n`-th enumerated domain point `q n` (totalized by `0`). -/
noncomputable def gAtIdx (g : ℚ →. ℚ) (q : ℕ → ℚ) (n : ℕ) : ℚ :=
  evalOrZero (g (q n))

/-- Definitional equality for `gAtIdx`. -/
theorem gAtIdx_def (g : ℚ →. ℚ) (q : ℕ → ℚ) (n : ℕ) :
    gAtIdx g q n = evalOrZero (g (q n)) := rfl

/-- Unfolding equation for `gAtIdx`. -/
@[simp, grind =]
theorem gAtIdx_apply (g : ℚ →. ℚ) (q : ℕ → ℚ) (n : ℕ) :
    gAtIdx g q n = evalOrZero (g (q n)) := rfl

/-- Evaluating `gAtIdx` when `r ∈ g (q n)` returns `r`. -/
theorem gAtIdx_eq_of_mem {g : ℚ →. ℚ} {q : ℕ → ℚ} {n : ℕ} {r : ℚ}
    (hr : r ∈ g (q n)) : gAtIdx g q n = r :=
  evalOrZero_of_mem hr

/-- At every index `n` of a Solovay domain enumeration, `gAtIdx g q n ∈ g (q n)`. -/
theorem gAtIdx_mem {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) {n : ℕ} : gAtIdx g q n ∈ g (q n) := by
  have hdom : (g (q n)).Dom := hq.dom n
  rw [gAtIdx_apply, evalOrZero_of_mem (Part.get_mem hdom)]
  exact Part.get_mem hdom

/-- Indexing `g` along a Solovay domain enumeration yields a total computable sequence
`ℕ → ℚ`. -/
theorem computable_gAtIdx {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hg : Partrec g) (hq : IsSolovayDomEnum g q) : Computable (gAtIdx g q) :=
  Partrec.of_eq_tot (hg.comp hq.computable) fun _ ↦ gAtIdx_mem hq

end DomainEnumeration

/-! ### Maximal domain threshold `b` and accumulation from above -/

section MaximalThreshold

/-- The maximal real $b \le 1$ such that $g(p)\downarrow$ for every rational $p \in [0, b)$. -/
noncomputable def maxDomThreshold (g : ℚ →. ℚ) : ℝ :=
  sSup {r : ℝ | r ≤ 1 ∧ ∀ p : ℚ, 0 ≤ p → (p : ℝ) < r → (g p).Dom}

/-- Definitional equality for `maxDomThreshold`. -/
theorem maxDomThreshold_def (g : ℚ →. ℚ) : maxDomThreshold g =
    sSup {r : ℝ | r ≤ 1 ∧ ∀ p : ℚ, 0 ≤ p → (p : ℝ) < r → (g p).Dom} := rfl

/-- For any $\mathbb{Q}$-translation function $g$ from $\beta$ to $\alpha$, we have
$\beta \le b$. -/
theorem le_maxDomThreshold_of_isQTranslationFun {g : ℚ →. ℚ} {α β : ℝ}
    (hg : IsQTranslationFun g β α) :
    β ≤ maxDomThreshold g := by
  refine le_csSup ⟨1, fun _ hr ↦ hr.1⟩ ⟨isQTranslationFun_le_one hg, fun p hp0 hpb ↦ ?_⟩
  exact (hg.exists_mem_lt ⟨hp0, hpb⟩).choose_spec.1.fst

/-- For any $\mathbb{Q}$-translation function $g$ from $\beta$ to $\alpha$, we have
$b \le 1$. -/
theorem maxDomThreshold_le_one {g : ℚ →. ℚ} {α β : ℝ}
    (hg : IsQTranslationFun g β α) :
    maxDomThreshold g ≤ 1 := by
  have hβ_mem : β ∈ {r : ℝ | r ≤ 1 ∧ ∀ p : ℚ, 0 ≤ p → (p : ℝ) < r → (g p).Dom} :=
    ⟨isQTranslationFun_le_one hg,
      fun p hp0 hpb ↦ (hg.exists_mem_lt ⟨hp0, hpb⟩).choose_spec.1.fst⟩
  exact csSup_le ⟨β, hβ_mem⟩ fun _ hr ↦ hr.1

/-- Every rational $p \in [0, b)$ belongs to $\mathrm{dom}(g)$. -/
theorem dom_of_lt_maxDomThreshold {g : ℚ →. ℚ} {α β : ℝ}
    (hg : IsQTranslationFun g β α) {p : ℚ} (hp0 : 0 ≤ p)
    (hpb : (p : ℝ) < maxDomThreshold g) : (g p).Dom := by
  let S : Set ℝ := {r : ℝ | r ≤ 1 ∧ ∀ p : ℚ, 0 ≤ p → (p : ℝ) < r → (g p).Dom}
  have hβ_mem : β ∈ S :=
    ⟨isQTranslationFun_le_one hg,
      fun q hq0 hqb ↦ (hg.exists_mem_lt ⟨hq0, hqb⟩).choose_spec.1.fst⟩
  have hbdd : BddAbove S := ⟨1, fun _ h ↦ h.1⟩
  obtain ⟨r, hr, hpr⟩ := (lt_csSup_iff hbdd ⟨β, hβ_mem⟩).mp hpb
  exact hr.2 p hp0 hpr

/-- When $g$ is defined on all of $\mathbb{Q} \cap [0, 1)$, its maximal domain threshold is
$b = 1$. -/
theorem maxDomThreshold_eq_one_of_total {g : ℚ →. ℚ}
    (htot : ∀ p : ℚ, 0 ≤ p → p < 1 → (g p).Dom) :
    maxDomThreshold g = 1 := by
  have h1_mem : (1 : ℝ) ∈ {r : ℝ | r ≤ 1 ∧ ∀ p : ℚ, 0 ≤ p → (p : ℝ) < r → (g p).Dom} :=
    ⟨le_rfl, fun p hp0 hp1 ↦ htot p hp0 (by exact_mod_cast hp1)⟩
  exact le_antisymm (csSup_le ⟨1, h1_mem⟩ fun _ hr ↦ hr.1)
    (le_csSup ⟨1, fun _ hr ↦ hr.1⟩ h1_mem)

/-- If $\beta$ is not left-c.e. or $\beta < b$, then every right neighborhood
$(\beta, \beta + \varepsilon)$ contains an enumerated domain point $q_n \in \mathrm{dom}(g)$. -/
theorem exists_mem_domEnum_gt_lt {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α)
    (hcase : ¬ IsLeftComputableReal β ∨ β < maxDomThreshold g)
    {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, β < (q n : ℝ) ∧ (q n : ℝ) < β + ε := by
  rcases hcase with hnot_lce | hlt_b
  · by_contra hno
    push Not at hno
    obtain ⟨r₀, hr₀_lo, hr₀_hi⟩ := exists_rat_btwn (lt_add_of_pos_right β hε)
    have hnot_rat : ∀ p : ℚ, (p : ℝ) ≠ β := fun p hp ↦
      hnot_lce (hp ▸ isLeftComputableReal_ratCast p)
    have hcut_iff : ∀ p : ℚ, (p : ℝ) < β ↔ p < 0 ∨ ∃ n : ℕ, q n = p ∧ p < r₀ := by
      intro p
      constructor
      · intro hpβ
        rcases lt_or_ge p 0 with hp0 | hp0
        · exact Or.inl hp0
        · have hdom : (g p).Dom := (hg.exists_mem_lt ⟨hp0, hpβ⟩).choose_spec.1.fst
          obtain ⟨n, hn⟩ := (hq.dom_iff p).mp hdom
          refine Or.inr ⟨n, hn, ?_⟩
          exact Rat.cast_lt (K := ℝ).mp (hpβ.trans hr₀_lo)
      · rintro (hp0 | ⟨n, rfl, hpr₀⟩)
        · have hp0_real : (p : ℝ) < 0 := by simpa using Rat.cast_lt (K := ℝ).mpr hp0
          exact hp0_real.trans hβ
        · by_contra hge
          push Not at hge
          have hgt : β < (q n : ℝ) := lt_of_le_of_ne hge (hnot_rat (q n)).symm
          have hlt_eps : (q n : ℝ) < β + ε := (Rat.cast_lt (K := ℝ).mpr hpr₀).trans hr₀_hi
          exact not_le_of_gt hlt_eps (hno n hgt)
    let R : ℚ × ℕ → Prop := fun pn ↦ pn.1 < 0 ∨ (q pn.2 = pn.1 ∧ pn.1 < r₀)
    have hR_comp : ComputablePred R := by
      let bFn : ℚ × ℕ → Bool := fun pn ↦
        decide (pn.1 < 0) || (decide (q pn.2 = pn.1) && decide (pn.1 < r₀))
      refine ComputablePred.computable_iff.mpr ⟨bFn, ?_, funext fun pn ↦ propext ?_⟩
      · exact Primrec.or.to_comp.comp
          (computable_ratLtBool.comp Computable.fst (Computable.const 0))
          (Primrec.and.to_comp.comp
            (computable_ratEqBool.comp (hq.computable.comp Computable.snd) Computable.fst)
            (computable_ratLtBool.comp Computable.fst (Computable.const r₀)))
      · simp [bFn, R]
    have hcut_re : REPred fun p : ℚ ↦ (p : ℝ) < β :=
      (ComputablePred.rePred_exists (p := fun p n ↦ p < 0 ∨ (q n = p ∧ p < r₀)) hR_comp).of_eq
        fun p ↦ by
          rw [hcut_iff p]
          exact ⟨fun ⟨n, h⟩ ↦ h.imp_right fun h2 ↦ ⟨n, h2⟩,
            fun h ↦ h.elim (fun h0 ↦ ⟨0, Or.inl h0⟩) fun ⟨n, hn⟩ ↦ ⟨n, Or.inr hn⟩⟩
    exact hnot_lce (isLeftComputableReal_iff_rePred_lt.mpr hcut_re)
  · obtain ⟨p, hp_lo, hp_hi⟩ := exists_rat_btwn (lt_min hlt_b (lt_add_of_pos_right β hε))
    have hp0 : 0 ≤ p := Rat.cast_nonneg.mp (hβ.le.trans hp_lo.le)
    have hdom : (g p).Dom :=
      dom_of_lt_maxDomThreshold hg hp0 (hp_hi.trans_le (min_le_left _ _))
    obtain ⟨n, hn⟩ := (hq.dom_iff p).mp hdom
    exact ⟨n, hn ▸ hp_lo, hn ▸ (hp_hi.trans_le (min_le_right _ _))⟩

/-- Under the same hypothesis, `q` admits a strictly increasing index subsequence converging to
$\beta$ strictly from above. -/
theorem exists_strictMono_domEnum_gt_tendsto {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hg : IsQTranslationFun g β α)
    (hcase : ¬ IsLeftComputableReal β ∨ β < maxDomThreshold g)
    {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k : ℕ, β < (q (φ k) : ℝ)) ∧
      Filter.Tendsto (fun k ↦ (q (φ k) : ℝ)) Filter.atTop (𝓝 β) := by
  have hstep : ∀ (prev : ℕ) (k : ℕ), ∃ n : ℕ, prev < n ∧
      β < (q n : ℝ) ∧ (q n : ℝ) < β + 1 / ((k : ℝ) + 1) := by
    intro prev k
    let S : Finset ℕ := (Finset.range (prev + 1)).filter fun m ↦ β < (q m : ℝ)
    let δ : ℝ := min (1 / ((k : ℝ) + 1))
      (if hS : S.Nonempty then S.inf' hS (fun m ↦ (q m : ℝ) - β) else 1)
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; refine lt_min (by positivity) ?_
      split_ifs with hS
      · rw [Finset.lt_inf'_iff]; intro m hm
        exact sub_pos.mpr (Finset.mem_filter.mp hm).2
      · exact zero_lt_one
    obtain ⟨n, hn_gt, hn_lt⟩ := exists_mem_domEnum_gt_lt hβ hg hcase hq hδ_pos
    have hδ_le : δ ≤ 1 / ((k : ℝ) + 1) := min_le_left _ _
    refine ⟨n, ?_, hn_gt, by linarith⟩
    by_contra hle
    push Not at hle
    have hnS : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn_gt⟩
    have hinf_le : δ ≤ (q n : ℝ) - β := by
      refine (min_le_right _ _).trans ?_
      split_ifs with hS
      · exact Finset.inf'_le _ hnS
      · exact absurd ⟨n, hnS⟩ hS
    linarith
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0))
    fun k prev ↦ Classical.choose (hstep prev (k + 1))
  have hφ_prop : ∀ k : ℕ, β < (q (φ k) : ℝ) ∧ (q (φ k) : ℝ) < β + 1 / ((k : ℝ) + 1) := by
    intro k; cases k with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2
    | succ k => exact (Classical.choose_spec (hstep (φ k) (k + 1))).2
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ (Classical.choose_spec (hstep (φ k) (k + 1))).1
  refine ⟨φ, hφ_strict, fun k ↦ (hφ_prop k).1, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hφ_prop k).1)]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hinv_lt : 1 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hk_pos]
    have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    have h2 : (N : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : N ≤ k + 1)
    nlinarith
  linarith [(hφ_prop k).2]

end MaximalThreshold

/-! ### Claim 1: Prefix index sets `Q_n` and half-monotone translation function `g̃` -/

section HalfMonotoneGTilde

/-- The finite prefix index list $Q_n = \{m \le n \mid q_m \le q_n\}$. -/
def QPrefixIndices (q : ℕ → ℚ) (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun m ↦ decide (q m ≤ q n)

/-- Definitional equality for `QPrefixIndices`. -/
theorem QPrefixIndices_def (q : ℕ → ℚ) (n : ℕ) : QPrefixIndices q n =
    (List.range (n + 1)).filter fun m ↦ decide (q m ≤ q n) := rfl

/-- Membership characterization for `QPrefixIndices`. -/
@[simp, grind =]
theorem mem_QPrefixIndices_iff {q : ℕ → ℚ} {m n : ℕ} :
    m ∈ QPrefixIndices q n ↔ m ≤ n ∧ q m ≤ q n := by
  simp [QPrefixIndices]

/-- Every index `n` belongs to its own prefix index list `QPrefixIndices q n`. -/
theorem self_mem_QPrefixIndices (q : ℕ → ℚ) (n : ℕ) : n ∈ QPrefixIndices q n :=
  mem_QPrefixIndices_iff.mpr ⟨le_rfl, le_rfl⟩

private lemma computable₂_of_prod {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    (f : α → β → σ) (hf : Computable fun p : α × β ↦ f p.1 p.2) :
    Computable₂ f := hf

/-- Computing the prefix index list `QPrefixIndices q n` is computable in `n`. -/
theorem computable_QPrefixIndices {q : ℕ → ℚ} (hq : Computable q) :
    Computable (QPrefixIndices q) := by
  have hrec := Computable.nat_rec (α := ℕ) (σ := List ℕ)
    Computable.succ
    (Computable.const [])
    (computable₂_of_prod
      (fun (n : ℕ) (mAcc : ℕ × List ℕ) ↦
        bif decide (q mAcc.1 ≤ q n) then mAcc.2 ++ [mAcc.1] else mAcc.2)
      (Computable.cond
        (computable_ratLeBool.comp (hq.comp (Computable.fst.comp Computable.snd))
          (hq.comp Computable.fst))
        (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
          (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd)))
  refine hrec.of_eq fun n ↦ ?_
  suffices ∀ k : ℕ,
      Nat.rec ([] : List ℕ)
        (fun m acc ↦ bif decide (q m ≤ q n) then acc ++ [m] else acc) k =
      (List.range k).filter fun m ↦ decide (q m ≤ q n) by
    simpa [QPrefixIndices] using this (n + 1)
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only
    rw [ih, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    by_cases hk : q k ≤ q n <;> simp [hk]

/-- The half-monotone value $\tilde{g}(q_n) = \max \{ g(q_m) : m \le n,\; q_m \le q_n \}$. -/
noncomputable def gTildeAtIdx (g : ℚ →. ℚ) (q : ℕ → ℚ) (n : ℕ) : ℚ :=
  (QPrefixIndices q n).foldl (fun acc m ↦ Max.max acc (gAtIdx g q m)) (gAtIdx g q n)

/-- Definitional equality for `gTildeAtIdx`. -/
theorem gTildeAtIdx_def (g : ℚ →. ℚ) (q : ℕ → ℚ) (n : ℕ) : gTildeAtIdx g q n =
    (QPrefixIndices q n).foldl (fun acc m ↦ Max.max acc (gAtIdx g q m)) (gAtIdx g q n) := rfl

/-- The sequence `n ↦ gTildeAtIdx g q n` is computable. -/
theorem computable_gTildeAtIdx {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hg : Partrec g) (hq : IsSolovayDomEnum g q) :
    Computable (gTildeAtIdx g q) := by
  have hrec := Computable.nat_rec (α := ℕ) (σ := ℚ)
    Computable.succ
    (computable_gAtIdx hg hq)
    (computable₂_of_prod
      (fun (n : ℕ) (mAcc : ℕ × ℚ) ↦
        bif decide (q mAcc.1 ≤ q n) then Max.max mAcc.2 (gAtIdx g q mAcc.1) else mAcc.2)
      (Computable.cond
        (computable_ratLeBool.comp (hq.computable.comp (Computable.fst.comp Computable.snd))
          (hq.computable.comp Computable.fst))
        (computable_ratMax.comp (Computable.snd.comp Computable.snd)
          ((computable_gAtIdx hg hq).comp (Computable.fst.comp Computable.snd)))
        (Computable.snd.comp Computable.snd)))
  refine hrec.of_eq fun n ↦ ?_
  suffices ∀ k : ℕ,
      Nat.rec (gAtIdx g q n)
        (fun m acc ↦ bif decide (q m ≤ q n) then Max.max acc (gAtIdx g q m) else acc) k =
      ((List.range k).filter fun m ↦ decide (q m ≤ q n)).foldl
        (fun acc m ↦ Max.max acc (gAtIdx g q m)) (gAtIdx g q n) by
    simpa [gTildeAtIdx, QPrefixIndices] using this (n + 1)
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only
    rw [ih, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    by_cases hk : q k ≤ q n <;> simp [hk]

/-- Lower bound $g(q_n) \le \tilde{g}(q_n)$. -/
theorem gAtIdx_le_gTildeAtIdx (g : ℚ →. ℚ) (q : ℕ → ℚ) (n : ℕ) :
    gAtIdx g q n ≤ gTildeAtIdx g q n :=
  (foldl_max_spec (gAtIdx g q) (QPrefixIndices q n) (gAtIdx g q n)).1

/-- Every $m \in Q_n$ satisfies $g(q_m) \le \tilde{g}(q_n)$. -/
theorem gTildeAtIdx_le_of_mem_QPrefixIndices (g : ℚ →. ℚ) (q : ℕ → ℚ) {m n : ℕ}
    (hm : m ∈ QPrefixIndices q n) : gAtIdx g q m ≤ gTildeAtIdx g q n :=
  (foldl_max_spec (gAtIdx g q) (QPrefixIndices q n) (gAtIdx g q n)).2.1 m hm

/-- The maximum $\tilde{g}(q_n)$ is attained at some index $m \in Q_n$. -/
theorem exists_mem_QPrefixIndices_gTildeAtIdx_eq (g : ℚ →. ℚ) (q : ℕ → ℚ) (n : ℕ) :
    ∃ m ∈ QPrefixIndices q n, gTildeAtIdx g q n = gAtIdx g q m := by
  rcases (foldl_max_spec (gAtIdx g q) (QPrefixIndices q n) (gAtIdx g q n)).2.2 with heq | hex
  · exact ⟨n, self_mem_QPrefixIndices q n, heq⟩
  · exact hex

/-- Every value $\tilde{g}(q_n)$ lies in $[0, 1)$. -/
theorem gTildeAtIdx_bounds {g : ℚ →. ℚ} {α β : ℝ}
    (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q) (n : ℕ) :
    0 ≤ gTildeAtIdx g q n ∧ gTildeAtIdx g q n < 1 := by
  obtain ⟨m, _, heq⟩ := exists_mem_QPrefixIndices_gTildeAtIdx_eq g q n
  rw [heq]
  exact hg.range_bounds (gAtIdx_mem hq)

/-- For $q_n \in \mathrm{LC}(\beta)$, we have $\tilde{g}(q_n) < \alpha$. -/
theorem gTildeAtIdx_lt_alpha_of_leftCut {g : ℚ →. ℚ} {α β : ℝ}
    (hg : IsQTranslationFun g β α) {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q)
    {n : ℕ} (hn : q n ∈ leftCut β) :
    (gTildeAtIdx g q n : ℝ) < α := by
  obtain ⟨m, hm, heq⟩ := exists_mem_QPrefixIndices_gTildeAtIdx_eq g q n
  rw [heq]
  have hm_bounds := hg.dom_bounds (gAtIdx_mem hq (n := m))
  have hm_lt : (q m : ℝ) < β :=
    (Rat.cast_le (K := ℝ).mpr (mem_QPrefixIndices_iff.mp hm).2).trans_lt hn.2
  exact hg.lt_of_mem ⟨hm_bounds.1, hm_lt⟩ (gAtIdx_mem hq)

/-- For every $q_n \in \mathrm{LC}(\beta)$,
$0 < \alpha - \tilde{g}(q_n) \le \alpha - g(q_n) < c(\beta - q_n)$. -/
theorem gTildeAtIdx_solovay_bound {g : ℚ →. ℚ} {α β c : ℝ}
    (hg : IsQTranslationFun g β α)
    (hc : ∀ p ∈ leftCut β, ∀ r ∈ g p, α - (r : ℝ) < c * (β - (p : ℝ)))
    {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q) {n : ℕ} (hn : q n ∈ leftCut β) :
    0 < α - (gTildeAtIdx g q n : ℝ) ∧
      α - (gTildeAtIdx g q n : ℝ) ≤ α - (gAtIdx g q n : ℝ) ∧
      α - (gAtIdx g q n : ℝ) < c * (β - (q n : ℝ)) := by
  refine ⟨sub_pos.mpr (gTildeAtIdx_lt_alpha_of_leftCut hg hq hn), ?_, ?_⟩
  · linarith [Rat.cast_le (K := ℝ).mpr (gAtIdx_le_gTildeAtIdx g q n)]
  · exact hc (q n) hn (gAtIdx g q n) (gAtIdx_mem hq)

/-- Whenever $m \le n$ and $q_m \le q_n$, we have $Q_m \subseteq Q_n$ and
$\tilde{g}(q_m) \le \tilde{g}(q_n)$. -/
theorem gTildeAtIdx_halfMono {g : ℚ →. ℚ} {q : ℕ → ℚ} {m n : ℕ}
    (hmn : m ≤ n) (hqmn : q m ≤ q n) :
    (∀ k ∈ QPrefixIndices q m, k ∈ QPrefixIndices q n) ∧
      gTildeAtIdx g q m ≤ gTildeAtIdx g q n := by
  have hsub : ∀ k ∈ QPrefixIndices q m, k ∈ QPrefixIndices q n := fun k hk ↦ by
    rw [mem_QPrefixIndices_iff] at hk ⊢
    exact ⟨hk.1.trans hmn, hk.2.trans hqmn⟩
  exact ⟨hsub, foldl_max_le_of_subset (gAtIdx g q) hsub
    ⟨m, hsub m (self_mem_QPrefixIndices q m), le_rfl⟩⟩

/-- The partial computable rational function $\tilde{g} : \mathbb{Q} \rightharpoonup \mathbb{Q}$
defined on $\mathrm{dom}(g)$ by $\tilde{g}(q_n) = \max\{g(q) : q \in Q_n\}$. -/
noncomputable def gTildeOnQ (g : ℚ →. ℚ) (q : ℕ → ℚ) (r : ℚ) : Part ℚ :=
  (Nat.rfind fun n : ℕ ↦ Part.some (decide (q n = r))).map (gTildeAtIdx g q)

/-- Definitional equality for `gTildeOnQ`. -/
theorem gTildeOnQ_def (g : ℚ →. ℚ) (q : ℕ → ℚ) (r : ℚ) : gTildeOnQ g q r =
    (Nat.rfind fun n : ℕ ↦ Part.some (decide (q n = r))).map (gTildeAtIdx g q) := rfl

/-- The partial function `gTildeOnQ g q : ℚ →. ℚ` is partially computable (`Partrec`). -/
theorem partrec_gTildeOnQ {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hg : Partrec g) (hq : IsSolovayDomEnum g q) :
    Partrec (gTildeOnQ g q) :=
  (Partrec.rfind (Computable₂.mk (computable_ratEqBool.comp
      (hq.computable.comp Computable.snd) Computable.fst)).partrec₂).map
    ((computable_gTildeAtIdx hg hq).comp Computable.snd).to₂

/-- At every enumerated point `q n`, `gTildeOnQ g q (q n)` evaluates to `gTildeAtIdx g q n`. -/
theorem gTildeOnQ_apply_eq {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) (n : ℕ) :
    gTildeAtIdx g q n ∈ gTildeOnQ g q (q n) := by
  dsimp only [gTildeOnQ]
  rw [Part.mem_map_iff]
  refine ⟨n, mem_rfind_bool_iff.mpr ⟨by simp, fun m hm ↦ ?_⟩, rfl⟩
  simp only [decide_eq_false_iff_not]
  exact fun heq ↦ (ne_of_lt hm) (hq.injective heq)

/-- Domain coincidence $\mathrm{dom}(\tilde{g}) = \mathrm{dom}(g)$. -/
theorem gTildeOnQ_dom_iff {g : ℚ →. ℚ} {q : ℕ → ℚ}
    (hq : IsSolovayDomEnum g q) (r : ℚ) :
    (gTildeOnQ g q r).Dom ↔ (g r).Dom := by
  constructor
  · intro hdom
    obtain ⟨_, hmem⟩ := Part.dom_iff_mem.mp hdom
    dsimp only [gTildeOnQ] at hmem
    rw [Part.mem_map_iff] at hmem
    obtain ⟨n, hn, _⟩ := hmem
    have hspec := decide_eq_true_eq.mp (mem_rfind_bool_iff.mp hn).1
    exact (hq.dom_iff r).mpr ⟨n, hspec⟩
  · intro hr
    obtain ⟨n, rfl⟩ := (hq.dom_iff r).mp hr
    exact Part.dom_iff_mem.mpr ⟨gTildeAtIdx g q n, gTildeOnQ_apply_eq hq n⟩

/-- The half-monotone function $\tilde{g}$ witnesses $\alpha \le_{\mathrm{S}} \beta$ with the
same Solovay constant $c$ as $g$. -/
theorem gTildeOnQ_solovayReducibleVia {g : ℚ →. ℚ} {α β : ℝ}
    (hβ : 0 < β) (hS : SolovayReducibleVia g α β)
    {q : ℕ → ℚ} (hq : IsSolovayDomEnum g q) :
    SolovayReducibleVia (gTildeOnQ g q) α β := by
  obtain ⟨hg, c, hc⟩ := hS
  refine ⟨⟨partrec_gTildeOnQ hg.1 hq, ?_, ?_, ?_⟩, c, ?_⟩
  · intro r v hv
    dsimp only [gTildeOnQ] at hv
    rw [Part.mem_map_iff] at hv
    obtain ⟨n, hn, rfl⟩ := hv
    have hqn : q n = r := decide_eq_true_eq.mp (mem_rfind_bool_iff.mp hn).1
    subst hqn
    exact ⟨(hg.dom_bounds (gAtIdx_mem hq)).1, (hg.dom_bounds (gAtIdx_mem hq)).2,
      (gTildeAtIdx_bounds hg hq n).1, (gTildeAtIdx_bounds hg hq n).2⟩
  · intro r hr
    obtain ⟨n, rfl⟩ := (hq.dom_iff r).mp (hg.exists_mem_lt hr).choose_spec.1.fst
    exact ⟨gTildeAtIdx g q n, gTildeOnQ_apply_eq hq n, gTildeAtIdx_lt_alpha_of_leftCut hg hq hr⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, _, hlim⟩ := hg.exists_delta_lt hβ hε
    refine Filter.eventually_comap.mpr
      (Filter.Eventually.mono (ioo_mem_nhdsWithin_Iio_step1 (sub_lt_self β hδ)) ?_)
    rintro x ⟨hlo, hhi⟩ r rfl
    have hr0 : 0 ≤ r := Rat.cast_nonneg.mp ((sub_nonneg.mpr (by linarith)).trans hlo.le)
    obtain ⟨n, rfl⟩ := (hq.dom_iff r).mp (hg.exists_mem_lt ⟨hr0, hhi⟩).choose_spec.1.fst
    rw [evalOrZero_of_mem (gTildeOnQ_apply_eq hq n), Real.dist_eq, abs_lt]
    obtain ⟨r', hr', _, hgap⟩ := hlim (q n) hlo hhi
    have hr'_eq : gAtIdx g q n = r' := gAtIdx_eq_of_mem hr'
    have hge : (r' : ℝ) ≤ (gTildeAtIdx g q n : ℝ) := by
      rw [← hr'_eq]; exact Rat.cast_le.mpr (gAtIdx_le_gTildeAtIdx g q n)
    have hlt_alpha : (gTildeAtIdx g q n : ℝ) < α :=
      gTildeAtIdx_lt_alpha_of_leftCut hg hq ⟨hr0, hhi⟩
    exact ⟨by linarith, by linarith⟩
  · intro r hr v hv
    obtain ⟨n, rfl⟩ := (hq.dom_iff r).mp (hg.exists_mem_lt hr).choose_spec.1.fst
    have hveq : v = gTildeAtIdx g q n := Part.mem_unique hv (gTildeOnQ_apply_eq hq n)
    rw [hveq]
    have hbd := gTildeAtIdx_solovay_bound hg hc hq hr
    exact hbd.2.1.trans_lt hbd.2.2

end HalfMonotoneGTilde

end Papers.arxiv_2410_15563
