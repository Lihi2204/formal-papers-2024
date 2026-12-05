module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, "On state complexity for
   subword-closed languages", arXiv:2407.10355, https://arxiv.org/abs/2407.10355. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10355.Defs
public import Papers.arxiv_2407_10355.RootUpward
public import Papers.arxiv_2407_10355.RootDownward
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Count
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Section 2.2 (Part 2): Extremal State Complexity `α(n)` of `√(↓(w))`

Formalization of Section 2.2 (second half) of Jérôme Guyot, *On state complexity for
subword-closed languages* (`arXiv:2407.10355`, `main.tex:493-551`).

## Main definitions

- `alphaOn`, `alpha`: maximal state complexity `α(n) = max_{|w| ≤ n} κ(√(↓(w)))` (`main.tex:496`)
- `ceilDivThree`, `wordU`, `sqrtDownClosureConjecture`: `c(n) = ⌈n/3⌉`, `U_n`, and the open
  conjecture `main.tex:539-544` (as a `Prop`, never an axiom)

## Main results

- `quotientComplexity_sqrt_downClosure_map`: invariance of `κ(√(↓(w)))` under alphabet embeddings
- `sqrt_downClosure_filter_of_count_le_one`: single-occurrence letters do not affect `√(↓(w))`
- `exists_append_two_lt_quotientComplexity_sqrt`: dividing-set increment lemma (`main.tex:517`)
- `alpha_mono` and `alpha_lt_add_two`: `α(n) ≤ α(n + 1)` and `α(n) < α(n + 2)` (`main.tex:501`)
- `quotientComplexity_sqrt_lt_alpha_of_two_unique` and
  `quotientComplexity_sqrt_lt_alphaOn_of_two_unique`: words of length `n + 2` with two letters
  appearing once do not attain `α(n + 2)` (`main.tex:526`)
-/

public section

namespace Papers.arxiv_2407_10355

open scoped List

variable {α β : Type*}

/-! ### Alphabet invariance and single-occurrence deletion (`main.tex:496-524`) -/

/-- For an injective map `f`, `u.map f <+ v.map f ↔ u <+ v`. -/
private theorem map_sublist_map_iff_of_injective {f : α → β} (hf : Function.Injective f)
    {u v : List α} : u.map f <+ v.map f ↔ u <+ v := by
  constructor
  · intro h
    generalize hu : u.map f = u' at h
    generalize hv : v.map f = v' at h
    induction h generalizing u v with
    | slnil =>
      cases u <;> cases v <;> simp_all
    | cons x h ih =>
      cases v with
      | nil => simp at hv
      | cons b vs =>
        simp only [List.map_cons, List.cons.injEq] at hv
        exact (ih hu hv.2).cons b
    | cons_cons x h ih =>
      cases u with
      | nil => simp at hu
      | cons a us =>
        cases v with
        | nil => simp at hv
        | cons b vs =>
          simp only [List.map_cons, List.cons.injEq] at hu hv
          have hab : a = b := hf (hu.1.trans hv.1.symm)
          subst hab
          exact (ih hu.2 hv.2).cons_cons a
  · exact List.Sublist.map f

/-- Lifting a word over `β` whose letters all lie in the range of `f` back to `List α`. -/
private theorem exists_map_eq_of_forall_mem_range {f : α → β} {y : List β}
    (hall : ∀ b ∈ y, ∃ a : α, f a = b) : ∃ y' : List α, y'.map f = y := by
  induction y with
  | nil => exact ⟨[], rfl⟩
  | cons b ys ih =>
    rcases hall b List.mem_cons_self with ⟨a, rfl⟩
    rcases ih (fun c hc ↦ hall c (List.mem_cons_of_mem _ hc)) with ⟨ys', rfl⟩
    exact ⟨a :: ys', rfl⟩

/-- Mapping a word through an injection `f : α ↪ β` preserves `κ(√(↓(w)))` whenever `α` is
nonempty. -/
theorem quotientComplexity_sqrt_downClosure_map [Nonempty α] (f : α ↪ β) (w : List α) :
    quotientComplexity (sqrtLang (downClosure ({w.map f} : Language β))) =
      quotientComplexity (sqrtLang (downClosure ({w} : Language α))) := by
  let L₁ := sqrtLang (downClosure ({w} : Language α))
  let L₂ := sqrtLang (downClosure ({w.map f} : Language β))
  let Φ : Language α → Language β := fun S ↦ { y | ∃ y' ∈ S, y'.map f = y }
  have hmap_sub : ∀ {u v : List α}, u.map f <+ v.map f ↔ u <+ v :=
    fun {_ _} ↦ map_sublist_map_iff_of_injective f.injective
  have hL₂_mem : ∀ y : List β, y ∈ L₂ ↔ ∃ y' ∈ L₁, y'.map f = y := by
    intro y
    constructor
    · intro hy
      have hsub : y ++ y <+ w.map f := mem_downClosure_singleton.mp (mem_sqrtLang.mp hy)
      have hall : ∀ b ∈ y, ∃ a : α, f a = b := fun b hb ↦ by
        rcases List.mem_map.mp (hsub.subset (List.mem_append_left y hb)) with ⟨a, -, rfl⟩
        exact ⟨a, rfl⟩
      rcases exists_map_eq_of_forall_mem_range hall with ⟨y', rfl⟩
      refine ⟨y', ?_, rfl⟩
      rw [mem_sqrtLang, mem_downClosure_singleton]
      rw [← List.map_append, hmap_sub] at hsub
      exact hsub
    · rintro ⟨y', hy', rfl⟩
      rw [mem_sqrtLang, mem_downClosure_singleton, ← List.map_append, hmap_sub]
      exact mem_downClosure_singleton.mp (mem_sqrtLang.mp hy')
  have hΦ_inj : Function.Injective Φ := by
    intro S₁ S₂ hEq
    ext x
    have hx : x.map f ∈ Φ S₁ ↔ x.map f ∈ Φ S₂ := by rw [hEq]
    constructor
    · intro h1
      rcases hx.mp ⟨x, h1, rfl⟩ with ⟨x', hx', heq⟩
      exact List.map_injective_iff.mpr f.injective heq ▸ hx'
    · intro h2
      rcases hx.mpr ⟨x, h2, rfl⟩ with ⟨x', hx', heq⟩
      exact List.map_injective_iff.mpr f.injective heq ▸ hx'
  have h0_mem : (0 : Language α) ∈ quotientSet L₁ := by
    obtain ⟨a₀⟩ := ‹Nonempty α›
    refine mem_quotientSet.mpr ⟨List.replicate (w.length + 1) a₀, ?_⟩
    ext y
    simp only [Language.mem_leftQuotient, Language.notMem_zero, iff_false]
    intro hy
    have hlen := (mem_downClosure_singleton.mp (mem_sqrtLang.mp hy)).length_le
    simp at hlen
    omega
  have hΦ0 : Φ 0 = 0 := by
    ext y
    constructor
    · rintro ⟨_, hy', -⟩; exact hy'
    · intro hy; exact hy.elim
  have hquot_map : ∀ x' : List α, L₂.leftQuotient (x'.map f) = Φ (L₁.leftQuotient x') := by
    intro x'
    ext y
    rw [Language.mem_leftQuotient, hL₂_mem]
    constructor
    · rintro ⟨z, hz, hz_eq⟩
      have htake : (z.take x'.length).map f = x'.map f := by
        rw [List.map_take, hz_eq, List.take_left' (by simp)]
      have htake' : z.take x'.length = x' := List.map_injective_iff.mpr f.injective htake
      have hdrop : (z.drop x'.length).map f = y := by
        rw [List.map_drop, hz_eq, List.drop_left' (by simp)]
      refine ⟨z.drop x'.length, ?_, hdrop⟩
      rw [Language.mem_leftQuotient]
      have hcat : x' ++ z.drop x'.length = z := by
        calc
          x' ++ z.drop x'.length = z.take x'.length ++ z.drop x'.length := by rw [htake']
          _ = z := List.take_append_drop _ _
      rwa [hcat]
    · rintro ⟨y', hy', rfl⟩
      have hy'' : x' ++ y' ∈ L₁ := by rwa [Language.mem_leftQuotient] at hy'
      exact ⟨x' ++ y', hy'', List.map_append⟩
  have hQ_eq : quotientSet L₂ = Φ '' quotientSet L₁ := by
    ext R
    constructor
    · intro hR
      rcases mem_quotientSet.mp hR with ⟨x, rfl⟩
      by_cases hall : ∀ b ∈ x, ∃ a : α, f a = b
      · rcases exists_map_eq_of_forall_mem_range hall with ⟨x', rfl⟩
        exact ⟨L₁.leftQuotient x', mem_quotientSet.mpr ⟨x', rfl⟩, (hquot_map x').symm⟩
      · push Not at hall
        rcases hall with ⟨b, hbx, hb_not⟩
        refine ⟨0, h0_mem, ?_⟩
        rw [hΦ0]
        ext y
        simp only [Language.notMem_zero, Language.mem_leftQuotient, false_iff]
        intro hxy
        rcases (hL₂_mem _).mp hxy with ⟨z, -, hz⟩
        have hb_mem : b ∈ z.map f := hz ▸ List.mem_append_left y hbx
        rcases List.mem_map.mp hb_mem with ⟨a, -, rfl⟩
        exact hb_not a rfl
    · rintro ⟨Q, hQ, rfl⟩
      rcases mem_quotientSet.mp hQ with ⟨x', rfl⟩
      exact mem_quotientSet.mpr ⟨x'.map f, hquot_map x'⟩
  rw [quotientComplexity_eq_ncard, quotientComplexity_eq_ncard, hQ_eq,
    Set.ncard_image_of_injective _ hΦ_inj]

/-- Deleting any set of letters that occur at most once in `w` does not change `√(↓(w))`. -/
theorem sqrt_downClosure_filter_of_count_le_one [DecidableEq α] (w : List α) (p : α → Bool)
    (hp : ∀ c : α, p c = false → w.count c ≤ 1) :
    sqrtLang (downClosure ({w.filter p} : Language α)) =
      sqrtLang (downClosure ({w} : Language α)) := by
  ext x
  rw [mem_sqrtLang, mem_sqrtLang, mem_downClosure_singleton, mem_downClosure_singleton]
  constructor
  · intro h
    exact h.trans List.filter_sublist
  · intro h
    have hx : x.filter p = x := by
      refine List.filter_eq_self.mpr fun c hc ↦ ?_
      by_contra hfalse
      have hpf : p c = false := by cases hpc : p c <;> simp_all
      have hc1 : 1 ≤ x.count c := List.count_pos_iff.mpr hc
      have hle : (x ++ x).count c ≤ w.count c := h.count_le c
      rw [List.count_append] at hle
      have hwc := hp c hpf
      omega
    have hfilt := h.filter p
    rwa [List.filter_append, hx] at hfilt

/-- Core dividing-set increment lemma (`main.tex:517-524`, repaired): given any word `w` over a
nonempty alphabet `α` and a fresh letter `c ∉ w`, there exists a word `v` of length `w.length + 2`
such that `κ(√(↓(w))) < κ(√(↓(v)))`. -/
theorem exists_append_two_lt_quotientComplexity_sqrt (w : List α) (c : α)
    (hc : c ∉ w) :
    ∃ v : List α, v.length = w.length + 2 ∧
      quotientComplexity (sqrtLang (downClosure ({w} : Language α))) <
        quotientComplexity (sqrtLang (downClosure ({v} : Language α))) := by
  classical
  let L := sqrtLang (downClosure ({w} : Language α))
  have hLfin : (L : Set (List α)).Finite := finite_sqrt_downClosure_singleton w
  let S : Finset (List α) := hLfin.toFinset
  have hSne : S.Nonempty := ⟨[], hLfin.mem_toFinset.mpr
    (mem_sqrtLang.mpr (mem_downClosure_singleton.mpr (List.nil_sublist w)))⟩
  obtain ⟨u, huS, humax⟩ := S.exists_max_image List.length hSne
  have huL : u ∈ L := hLfin.mem_toFinset.mp huS
  have humax' : ∀ z ∈ L, z.length ≤ u.length := fun z hz ↦ humax z (hLfin.mem_toFinset.mpr hz)
  have huu : u ++ u <+ w := mem_downClosure_singleton.mp (mem_sqrtLang.mp huL)
  rcases exists_split_of_append_sublist huu with ⟨j, -, huw₁, huw₂⟩
  let w₁ := w.take j
  let w₂ := w.drop j
  have hw_eq : w₁ ++ w₂ = w := List.take_append_drop j w
  let v := w₁ ++ [c] ++ w₂ ++ [c]
  have hv_len : v.length = w.length + 2 := by
    have := congrArg List.length hw_eq
    simp only [v, List.length_append, List.length_singleton] at this ⊢
    omega
  refine ⟨v, hv_len, ?_⟩
  let L' := sqrtLang (downClosure ({v} : Language α))
  have hfilter_v : v.filter (fun x ↦ decide (x ≠ c)) = w := by
    have hcw₁ : c ∉ w₁ := fun h ↦ hc (hw_eq ▸ List.mem_append_left w₂ h)
    have hcw₂ : c ∉ w₂ := fun h ↦ hc (hw_eq ▸ List.mem_append_right w₁ h)
    have hw₁f : w₁.filter (fun x ↦ decide (x ≠ c)) = w₁ :=
      List.filter_eq_self.mpr fun x hx ↦ decide_eq_true fun h ↦ hcw₁ (h ▸ hx)
    have hw₂f : w₂.filter (fun x ↦ decide (x ≠ c)) = w₂ :=
      List.filter_eq_self.mpr fun x hx ↦ decide_eq_true fun h ↦ hcw₂ (h ▸ hx)
    have hcf : ([c] : List α).filter (fun x ↦ decide (x ≠ c)) = [] := by simp
    simp only [v, List.filter_append, hw₁f, hw₂f, hcf, List.append_nil, hw_eq]
  have hmem_no_c : ∀ y : List α, c ∉ y → (y ∈ L' ↔ y ∈ L) := by
    intro y hcy
    rw [mem_sqrtLang, mem_sqrtLang, mem_downClosure_singleton, mem_downClosure_singleton]
    constructor
    · intro h
      have hyf : y.filter (fun x ↦ decide (x ≠ c)) = y :=
        List.filter_eq_self.mpr fun x hx ↦ decide_eq_true fun heq ↦ hcy (heq ▸ hx)
      have hf := h.filter (fun x ↦ decide (x ≠ c))
      rwa [List.filter_append, hyf, hfilter_v] at hf
    · intro h
      have hwv : w <+ v := by
        rw [← hw_eq]
        have h1 : w₁ <+ w₁ ++ [c] := List.sublist_append_left w₁ [c]
        have h2 : w₂ <+ w₂ ++ [c] := List.sublist_append_left w₂ [c]
        have h12 := h1.append h2
        simpa only [v, List.append_assoc] using h12
      exact h.trans hwv
  have hucL' : u ++ [c] ∈ L' := by
    rw [mem_sqrtLang, mem_downClosure_singleton]
    have h1 : u ++ [c] <+ w₁ ++ [c] := huw₁.append (List.Sublist.refl [c])
    have h2 : u ++ [c] <+ w₂ ++ [c] := huw₂.append (List.Sublist.refl [c])
    have h12 := h1.append h2
    simpa only [v, List.append_assoc] using h12
  have hquot_uc : L'.leftQuotient (u ++ [c]) = 1 := by
    ext y
    rw [Language.mem_leftQuotient, Language.mem_one]
    constructor
    · intro hy
      have hsub : (u ++ [c] ++ y) ++ (u ++ [c] ++ y) <+ v :=
        mem_downClosure_singleton.mp (mem_sqrtLang.mp hy)
      have hcv : v.count c = 2 := by
        have hcw₁ : c ∉ w₁ := fun h ↦ hc (hw_eq ▸ List.mem_append_left w₂ h)
        have hcw₂ : c ∉ w₂ := fun h ↦ hc (hw_eq ▸ List.mem_append_right w₁ h)
        simp [v, List.count_append, List.count_eq_zero.mpr hcw₁, List.count_eq_zero.mpr hcw₂]
      have hcle := hsub.count_le c
      rw [hcv] at hcle
      simp only [List.count_append, List.count_singleton_self] at hcle
      have hcy : c ∉ y := List.count_eq_zero.mp (by omega)
      have hcu : c ∉ u := fun h ↦ hc (huu.subset (List.mem_append_left u h))
      have huf : u.filter (fun x ↦ decide (x ≠ c)) = u :=
        List.filter_eq_self.mpr fun x hx ↦ decide_eq_true fun heq ↦ hcu (heq ▸ hx)
      have hyf : y.filter (fun x ↦ decide (x ≠ c)) = y :=
        List.filter_eq_self.mpr fun x hx ↦ decide_eq_true fun heq ↦ hcy (heq ▸ hx)
      have hcf : ([c] : List α).filter (fun x ↦ decide (x ≠ c)) = [] := by simp
      have hf := hsub.filter (fun x ↦ decide (x ≠ c))
      rw [hfilter_v] at hf
      simp only [List.filter_append, huf, hyf, hcf, List.append_nil] at hf
      have hle := humax' (u ++ y) (mem_sqrtLang.mpr (mem_downClosure_singleton.mpr hf))
      rw [List.length_append] at hle
      exact List.eq_nil_of_length_eq_zero (by omega)
    · rintro rfl
      simpa using hucL'
  have hquot_u : L.leftQuotient u = 1 := by
    ext y
    rw [Language.mem_leftQuotient, Language.mem_one]
    constructor
    · intro hy
      have hle := humax' (u ++ y) hy
      rw [List.length_append] at hle
      exact List.eq_nil_of_length_eq_zero (by omega)
    · rintro rfl
      simpa using huL
  let x₀ := List.replicate (v.length + 1) c
  have hx₀L : L.leftQuotient x₀ = 0 := by
    ext y
    simp only [Language.mem_leftQuotient, Language.notMem_zero, iff_false]
    intro hy
    have hlen := (mem_downClosure_singleton.mp (mem_sqrtLang.mp hy)).length_le
    simp only [x₀, List.length_append, List.length_replicate] at hlen
    omega
  have hx₀L' : L'.leftQuotient x₀ = 0 := by
    ext y
    simp only [Language.mem_leftQuotient, Language.notMem_zero, iff_false]
    intro hy
    have hlen := (mem_downClosure_singleton.mp (mem_sqrtLang.mp hy)).length_le
    simp only [x₀, List.length_append, List.length_replicate] at hlen
    omega
  have hcu : c ∉ u := fun h ↦ hc (huu.subset (List.mem_append_left u h))
  have hex_rep : ∀ Q ∈ quotientSet L,
      ∃ x : List α, L.leftQuotient x = Q ∧
        (Q = 0 → x = x₀) ∧ (Q = 1 → x = u) ∧ (Q ≠ 0 → c ∉ x) := by
    intro Q hQ
    by_cases hQ0 : Q = 0
    · refine ⟨x₀, hQ0 ▸ hx₀L, fun _ ↦ rfl, fun h ↦ ?_, fun h ↦ absurd hQ0 h⟩
      exfalso
      have : ([] : List α) ∈ (1 : Language α) := rfl
      rw [← h, hQ0] at this
      exact this
    · by_cases hQ1 : Q = 1
      · exact ⟨u, hQ1 ▸ hquot_u, fun h ↦ absurd h hQ0, fun _ ↦ rfl, fun _ ↦ hcu⟩
      · rcases mem_quotientSet.mp hQ with ⟨x, rfl⟩
        have hcx : c ∉ x := by
          intro hmem
          apply hQ0
          ext y
          simp only [Language.mem_leftQuotient, Language.notMem_zero, iff_false]
          intro hxy
          have hsub := mem_downClosure_singleton.mp (mem_sqrtLang.mp hxy)
          exact hc (hsub.subset (List.mem_append_left _ (List.mem_append_left y hmem)))
        exact ⟨x, rfl, fun h ↦ absurd h hQ0, fun h ↦ absurd h hQ1, fun _ ↦ hcx⟩
  let rep : quotientSet L → List α := fun Q ↦ (hex_rep Q.1 Q.2).choose
  have hrep_quot : ∀ Q : quotientSet L, L.leftQuotient (rep Q) = Q.1 :=
    fun Q ↦ (hex_rep Q.1 Q.2).choose_spec.1
  have hrep_0 : ∀ Q : quotientSet L, Q.1 = 0 → rep Q = x₀ :=
    fun Q ↦ (hex_rep Q.1 Q.2).choose_spec.2.1
  have hrep_1 : ∀ Q : quotientSet L, Q.1 = 1 → rep Q = u :=
    fun Q ↦ (hex_rep Q.1 Q.2).choose_spec.2.2.1
  have hrep_noc : ∀ Q : quotientSet L, Q.1 ≠ 0 → c ∉ rep Q :=
    fun Q ↦ (hex_rep Q.1 Q.2).choose_spec.2.2.2
  have hmap_sub : (fun Q : quotientSet L ↦ L'.leftQuotient (rep Q)) '' Set.univ ⊆
      quotientSet L' \ {1} := by
    rintro _ ⟨Q, -, rfl⟩
    refine ⟨mem_quotientSet.mpr ⟨rep Q, rfl⟩, ?_⟩
    simp only [Set.mem_singleton_iff]
    by_cases hQ0 : Q.1 = 0
    · rw [hrep_0 Q hQ0, hx₀L']
      intro h01
      have : ([] : List α) ∈ (1 : Language α) := rfl
      rw [← h01] at this
      exact this
    · by_cases hQ1 : Q.1 = 1
      · rw [hrep_1 Q hQ1]
        intro hu1
        have hc_mem : [c] ∈ L'.leftQuotient u := by rw [Language.mem_leftQuotient]; exact hucL'
        rw [hu1, Language.mem_one] at hc_mem
        exact List.cons_ne_nil c [] hc_mem
      · intro hEq1
        have hne_z : ∃ z : List α, z ≠ [] ∧ z ∈ Q.1 := by
          by_contra hall
          push Not at hall
          apply hQ1
          ext z
          rw [Language.mem_one]
          constructor
          · intro hz
            by_contra hzne
            exact hall z hzne hz
          · rintro rfl
            have hQne : ∃ y, y ∈ Q.1 := by
              by_contra hE
              push Not at hE
              apply hQ0
              ext y
              simp [hE y]
            rcases hQne with ⟨y, hy⟩
            rw [← hrep_quot Q] at hy ⊢
            have hyL : rep Q ++ y ∈ L := by rwa [Language.mem_leftQuotient] at hy
            have hrep_mem : rep Q ∈ L :=
              isDownwardClosed_iff.mp
                (isDownwardClosed_sqrtLang (isDownwardClosed_downClosure _))
                (List.sublist_append_left (rep Q) y) hyL
            simpa [Language.mem_leftQuotient] using hrep_mem
        rcases hne_z with ⟨z, hzne, hzQ⟩
        have hzQ' : z ∈ L.leftQuotient (rep Q) := hrep_quot Q ▸ hzQ
        have hxzL : rep Q ++ z ∈ L := by rwa [Language.mem_leftQuotient] at hzQ'
        have hcxz : c ∉ rep Q ++ z := fun h ↦
          hc ((mem_downClosure_singleton.mp (mem_sqrtLang.mp hxzL)).subset
            (List.mem_append_left _ h))
        have hxzL' : rep Q ++ z ∈ L' := (hmem_no_c _ hcxz).mpr hxzL
        have hz1 : z ∈ (1 : Language α) := by
          rw [← hEq1, Language.mem_leftQuotient]
          exact hxzL'
        rw [Language.mem_one] at hz1
        exact hzne hz1
  have hmap_inj : Function.Injective (fun Q : quotientSet L ↦ L'.leftQuotient (rep Q)) := by
    intro Q₁ Q₂ hEq
    dsimp only at hEq
    apply Subtype.ext
    by_contra hne
    by_cases h1 : Q₁.1 = 0
    · rw [hrep_0 Q₁ h1, hx₀L'] at hEq
      have h2 : Q₂.1 ≠ 0 := fun h ↦ hne (h1.trans h.symm)
      have hQ₂ne : ∃ z, z ∈ Q₂.1 := by
        by_contra hE
        push Not at hE
        apply h2
        ext z
        simp [hE z]
      rcases hQ₂ne with ⟨z, hz⟩
      have hz' : z ∈ L.leftQuotient (rep Q₂) := hrep_quot Q₂ ▸ hz
      have hxzL : rep Q₂ ++ z ∈ L := by rwa [Language.mem_leftQuotient] at hz'
      have hcxz : c ∉ rep Q₂ ++ z := fun h ↦
        hc ((mem_downClosure_singleton.mp (mem_sqrtLang.mp hxzL)).subset
          (List.mem_append_left _ h))
      have hz0 : z ∈ (0 : Language α) := by
        rw [hEq, Language.mem_leftQuotient]
        exact (hmem_no_c _ hcxz).mpr hxzL
      exact hz0
    · by_cases h2 : Q₂.1 = 0
      · rw [hrep_0 Q₂ h2, hx₀L'] at hEq
        have hQ₁ne : ∃ z, z ∈ Q₁.1 := by
          by_contra hE
          push Not at hE
          apply h1
          ext z
          simp [hE z]
        rcases hQ₁ne with ⟨z, hz⟩
        have hz' : z ∈ L.leftQuotient (rep Q₁) := hrep_quot Q₁ ▸ hz
        have hxzL : rep Q₁ ++ z ∈ L := by rwa [Language.mem_leftQuotient] at hz'
        have hcxz : c ∉ rep Q₁ ++ z := fun h ↦
          hc ((mem_downClosure_singleton.mp (mem_sqrtLang.mp hxzL)).subset
            (List.mem_append_left _ h))
        have hz0 : z ∈ (0 : Language α) := by
          rw [← hEq, Language.mem_leftQuotient]
          exact (hmem_no_c _ hcxz).mpr hxzL
        exact hz0
      · have hnoc₁ := hrep_noc Q₁ h1
        have hnoc₂ := hrep_noc Q₂ h2
        have hdiff : (∃ z, z ∈ Q₁.1 ∧ z ∉ Q₂.1) ∨ (∃ z, z ∈ Q₂.1 ∧ z ∉ Q₁.1) := by
          by_contra hall
          push Not at hall
          apply hne
          ext z
          exact ⟨fun hz ↦ hall.1 z hz, fun hz ↦ hall.2 z hz⟩
        rcases hdiff with ⟨z, hz1, hz2⟩ | ⟨z, hz2, hz1⟩
        · have hz1' : z ∈ L.leftQuotient (rep Q₁) := hrep_quot Q₁ ▸ hz1
          have hxz1 : rep Q₁ ++ z ∈ L := by rwa [Language.mem_leftQuotient] at hz1'
          have hcz : c ∉ z := fun h ↦
            hc ((mem_downClosure_singleton.mp (mem_sqrtLang.mp hxz1)).subset
              (List.mem_append_left _ (List.mem_append_right _ h)))
          have h1' : z ∈ L'.leftQuotient (rep Q₁) := by
            rw [Language.mem_leftQuotient]
            exact (hmem_no_c _ (by simp [hnoc₁, hcz])).mpr hxz1
          have h2' : z ∈ L'.leftQuotient (rep Q₂) := hEq ▸ h1'
          have hxz2' : rep Q₂ ++ z ∈ L' := by rwa [Language.mem_leftQuotient] at h2'
          have hxz2 : rep Q₂ ++ z ∈ L := (hmem_no_c _ (by simp [hnoc₂, hcz])).mp hxz2'
          have hz2_mem : z ∈ L.leftQuotient (rep Q₂) := by
            rw [Language.mem_leftQuotient]; exact hxz2
          exact hz2 (hrep_quot Q₂ ▸ hz2_mem)
        · have hz2' : z ∈ L.leftQuotient (rep Q₂) := hrep_quot Q₂ ▸ hz2
          have hxz2 : rep Q₂ ++ z ∈ L := by rwa [Language.mem_leftQuotient] at hz2'
          have hcz : c ∉ z := fun h ↦
            hc ((mem_downClosure_singleton.mp (mem_sqrtLang.mp hxz2)).subset
              (List.mem_append_left _ (List.mem_append_right _ h)))
          have h2' : z ∈ L'.leftQuotient (rep Q₂) := by
            rw [Language.mem_leftQuotient]
            exact (hmem_no_c _ (by simp [hnoc₂, hcz])).mpr hxz2
          have h1' : z ∈ L'.leftQuotient (rep Q₁) := hEq.symm ▸ h2'
          have hxz1' : rep Q₁ ++ z ∈ L' := by rwa [Language.mem_leftQuotient] at h1'
          have hxz1 : rep Q₁ ++ z ∈ L := (hmem_no_c _ (by simp [hnoc₁, hcz])).mp hxz1'
          have hz1_mem : z ∈ L.leftQuotient (rep Q₁) := by
            rw [Language.mem_leftQuotient]; exact hxz1
          exact hz1 (hrep_quot Q₁ ▸ hz1_mem)
  have hQ'fin : (quotientSet L').Finite := finite_quotientSet_sqrt_downClosure_singleton v
  have h1_mem_Q' : (1 : Language α) ∈ quotientSet L' :=
    mem_quotientSet.mpr ⟨u ++ [c], hquot_uc⟩
  have hle_diff : quotientComplexity L ≤ (quotientSet L' \ {1}).ncard := by
    rw [quotientComplexity_eq_ncard]
    calc
      (quotientSet L).ncard = Nat.card (quotientSet L) := (Nat.card_coe_set_eq _).symm
      _ = (Set.univ : Set (quotientSet L)).ncard := (Set.ncard_univ _).symm
      _ = ((fun Q : quotientSet L ↦ L'.leftQuotient (rep Q)) '' Set.univ).ncard :=
            (Set.ncard_image_of_injective Set.univ hmap_inj).symm
      _ ≤ (quotientSet L' \ {1}).ncard := Set.ncard_le_ncard hmap_sub hQ'fin.sdiff
  have hdiff_lt : (quotientSet L' \ {1}).ncard + 1 = (quotientSet L').ncard :=
    Set.ncard_sdiff_singleton_add_one h1_mem_Q' hQ'fin
  change quotientComplexity L < quotientComplexity L'
  rw [quotientComplexity_eq_ncard, quotientComplexity_eq_ncard]
  rw [quotientComplexity_eq_ncard] at hle_diff
  omega

/-! ### Extremal function `α(n)`, monotonicity, and conjecture (`main.tex:496-550`) -/

/-- Maximal state complexity of `√(↓(w))` over words of length `≤ n` on a fixed alphabet `α`
(`main.tex:496-498`). -/
noncomputable def alphaOn (α : Type*) (n : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ w : List α, w.length ≤ n ∧
    k = quotientComplexity (sqrtLang (downClosure ({w} : Language α))) }

/-- Universal maximal state complexity `α(n) = max_{|w| ≤ n} κ(√(↓(w)))` over arbitrary
alphabets (canonical model `List ℕ`, `main.tex:496-498`). -/
noncomputable def alpha (n : ℕ) : ℕ :=
  alphaOn ℕ n

/-- Upper bound on `κ(√(↓(w)))` depending only on `w.length` (`2 ^ (2 ^ w.length)`). -/
private theorem quotientComplexity_sqrt_downClosure_le_bound (w : List α) :
    quotientComplexity (sqrtLang (downClosure ({w} : Language α))) ≤ 2 ^ (2 ^ w.length) := by
  classical
  let L := sqrtLang (downClosure ({w} : Language α))
  let sub : Finset (List α) := w.sublists'.toFinset
  have hLsub : ∀ x ∈ L, x ∈ (sub : Set (List α)) := by
    intro x hx
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_sublists']
    exact (List.sublist_append_left x x).trans
      (mem_downClosure_singleton.mp (mem_sqrtLang.mp hx))
  have hQsub : quotientSet L ⊆ Set.powerset (sub : Set (List α)) := by
    rintro Q hQ
    rcases mem_quotientSet.mp hQ with ⟨x, rfl⟩
    intro y hy
    have hy' : y ∈ L.leftQuotient x := hy
    rw [Language.mem_leftQuotient] at hy'
    exact hLsub y (isDownwardClosed_iff.mp
      (isDownwardClosed_sqrtLang (isDownwardClosed_downClosure _))
      (List.sublist_append_right x y) hy')
  have hcard_sub : sub.card ≤ 2 ^ w.length :=
    (List.toFinset_card_le _).trans (List.length_sublists' w).le
  have hpow : (Set.powerset (sub : Set (List α))).ncard = 2 ^ sub.card := by
    have hcoe : Set.powerset (sub : Set (List α)) =
        (fun s : Finset (List α) ↦ (s : Set (List α))) ''
          (sub.powerset : Set (Finset (List α))) := by
      ext S
      simp only [Set.mem_powerset_iff, Set.mem_image, Finset.mem_coe, Finset.mem_powerset]
      constructor
      · intro hS
        have hSfin : S.Finite := sub.finite_toSet.subset hS
        exact ⟨hSfin.toFinset, fun x hx ↦ Finset.mem_coe.mp (hS (hSfin.mem_toFinset.mp hx)),
          hSfin.coe_toFinset⟩
      · rintro ⟨s, hs, rfl⟩
        exact Finset.coe_subset.mpr hs
    rw [hcoe, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
      Finset.card_powerset]
  rw [quotientComplexity_eq_ncard]
  calc
    (quotientSet L).ncard ≤ (Set.powerset (sub : Set (List α))).ncard :=
      Set.ncard_le_ncard hQsub sub.finite_toSet.powerset
    _ = 2 ^ sub.card := hpow
    _ ≤ 2 ^ (2 ^ w.length) := Nat.pow_le_pow_right (by norm_num) hcard_sub

/-- Every word `w : List α` of length `≤ n` has `κ(√(↓(w))) ≤ alphaOn α n`. -/
theorem quotientComplexity_sqrt_downClosure_le_alphaOn {w : List α} {n : ℕ} (hw : w.length ≤ n) :
    quotientComplexity (sqrtLang (downClosure ({w} : Language α))) ≤ alphaOn α n := by
  refine le_csSup ?_ ⟨w, hw, rfl⟩
  refine ⟨2 ^ (2 ^ n), ?_⟩
  rintro k ⟨u, hu, rfl⟩
  exact (quotientComplexity_sqrt_downClosure_le_bound u).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hu))

/-- `alphaOn α n` is attained by some word `w : List α` of length `≤ n`. -/
theorem exists_word_attaining_alphaOn (α : Type*) (n : ℕ) :
    ∃ w : List α, w.length ≤ n ∧
      quotientComplexity (sqrtLang (downClosure ({w} : Language α))) = alphaOn α n := by
  let S : Set ℕ := { k : ℕ | ∃ w : List α, w.length ≤ n ∧
    k = quotientComplexity (sqrtLang (downClosure ({w} : Language α))) }
  have hne : S.Nonempty := ⟨_, [], Nat.zero_le n, rfl⟩
  have hbdd : BddAbove S := ⟨2 ^ (2 ^ n), by
    rintro k ⟨u, hu, rfl⟩
    exact (quotientComplexity_sqrt_downClosure_le_bound u).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hu))⟩
  rcases Nat.sSup_mem hne hbdd with ⟨w, hw, hEq⟩
  exact ⟨w, hw, hEq.symm⟩

/-- Every word `w : List α` over any nonempty alphabet `α` with `w.length ≤ n` satisfies
`κ(√(↓(w))) ≤ alpha n`. -/
theorem quotientComplexity_sqrt_downClosure_le_alpha [Nonempty α] {w : List α} {n : ℕ}
    (hw : w.length ≤ n) :
    quotientComplexity (sqrtLang (downClosure ({w} : Language α))) ≤ alpha n := by
  classical
  let A : Finset α := w.toFinset
  let e : A ≃ Fin A.card := A.equivFin
  let f : A ↪ ℕ := ⟨fun x ↦ (e x).1, fun x y h ↦ e.injective (Fin.ext h)⟩
  by_cases hA : A.Nonempty
  · have : Nonempty A := hA.to_subtype
    let wA : List A := w.attach.map fun x ↦ ⟨x.1, List.mem_toFinset.mpr x.2⟩
    have hwA_len : wA.length = w.length := by simp [wA]
    let g : A ↪ α := Function.Embedding.subtype _
    have hwA_map : wA.map g = w := by
      simp [wA, g, List.map_map, Function.comp_def]
    have h1 : quotientComplexity (sqrtLang (downClosure ({w} : Language α))) =
        quotientComplexity (sqrtLang (downClosure ({wA} : Language A))) := by
      rw [← hwA_map]
      exact quotientComplexity_sqrt_downClosure_map g wA
    have h2 : quotientComplexity (sqrtLang (downClosure ({wA.map f} : Language ℕ))) =
        quotientComplexity (sqrtLang (downClosure ({wA} : Language A))) :=
      quotientComplexity_sqrt_downClosure_map f wA
    rw [h1, ← h2]
    exact quotientComplexity_sqrt_downClosure_le_alphaOn (by simpa [hwA_len] using hw)
  · have hwnil : w = [] := by
      cases w with
      | nil => rfl
      | cons a ws => exact absurd ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩ hA
    subst hwnil
    obtain ⟨a₀⟩ := ‹Nonempty α›
    let f₀ : Unit ↪ α := ⟨fun _ ↦ a₀, fun _ _ _ ↦ rfl⟩
    let f₁ : Unit ↪ ℕ := ⟨fun _ ↦ 0, fun _ _ _ ↦ rfl⟩
    have h1 := quotientComplexity_sqrt_downClosure_map f₀ ([] : List Unit)
    have h2 := quotientComplexity_sqrt_downClosure_map f₁ ([] : List Unit)
    simp only [List.map_nil] at h1 h2
    rw [h1, ← h2]
    exact quotientComplexity_sqrt_downClosure_le_alphaOn (Nat.zero_le n)

/-- `alphaOn α n ≤ alpha n` for every nonempty alphabet `α`. -/
theorem alphaOn_le_alpha [Nonempty α] (n : ℕ) : alphaOn α n ≤ alpha n := by
  rcases exists_word_attaining_alphaOn α n with ⟨w, hw, hEq⟩
  rw [← hEq]
  exact quotientComplexity_sqrt_downClosure_le_alpha hw

/-- When `α` has at least `max 1 (n / 2)` letters, `alphaOn α n = alpha n` (since letters
appearing once do not affect `√(↓(w))`). -/
theorem alphaOn_eq_alpha [Fintype α] (n : ℕ) (hcard : max 1 (n / 2) ≤ Fintype.card α) :
    alphaOn α n = alpha n := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  apply le_antisymm (alphaOn_le_alpha n)
  rcases exists_word_attaining_alphaOn ℕ n with ⟨w, hw, hEq⟩
  change alphaOn ℕ n ≤ alphaOn α n
  rw [← hEq]
  let p : ℕ → Bool := fun c ↦ decide (2 ≤ w.count c)
  let w' := w.filter p
  have hw'_eq : sqrtLang (downClosure ({w'} : Language ℕ)) =
      sqrtLang (downClosure ({w} : Language ℕ)) :=
    sqrt_downClosure_filter_of_count_le_one w p fun c hpc ↦ by
      simp only [p, decide_eq_false_iff_not, not_le] at hpc
      omega
  have hw'_len : w'.length ≤ n := (List.length_filter_le p w).trans hw
  let A : Finset ℕ := w'.toFinset
  have hA_card : A.card ≤ n / 2 := by
    have hsum : ∑ c ∈ A, w.count c ≤ w.length := by
      have hsub : A ⊆ w.toFinset := fun c hc ↦
        List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hc)).1
      calc
        ∑ c ∈ A, w.count c ≤ ∑ c ∈ w.toFinset, w.count c := Finset.sum_le_sum_of_subset hsub
        _ = w.length := List.sum_toFinset_count_eq_length w
    have h2 : 2 * A.card ≤ ∑ c ∈ A, w.count c := by
      calc
        2 * A.card = ∑ _c ∈ A, 2 := by simp [mul_comm]
        _ ≤ ∑ c ∈ A, w.count c := Finset.sum_le_sum fun c hc ↦ by
            have := (List.mem_filter.mp (List.mem_toFinset.mp hc)).2
            simpa [p] using this
    omega
  rw [← hw'_eq]
  by_cases hA : A.Nonempty
  · have : Nonempty A := hA.to_subtype
    let eA : A ≃ Fin A.card := A.equivFin
    let eα : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
    let f : A ↪ α := ⟨fun x ↦ eα ⟨(eA x).1, by omega⟩, fun x y h ↦
      eA.injective (Fin.ext (by simpa using congrArg Fin.val (eα.injective h)))⟩
    let g : A ↪ ℕ := Function.Embedding.subtype _
    let wA : List A := w'.attach.map fun x ↦ ⟨x.1, List.mem_toFinset.mpr x.2⟩
    have hwA_map : wA.map g = w' := by
      simp [wA, g, List.map_map, Function.comp_def]
    have h1 := quotientComplexity_sqrt_downClosure_map g wA
    have h2 := quotientComplexity_sqrt_downClosure_map f wA
    rw [hwA_map] at h1
    rw [h1, ← h2]
    exact quotientComplexity_sqrt_downClosure_le_alphaOn (by simpa [wA] using hw'_len)
  · have hw'nil : w' = [] := by
      cases hw' : w' with
      | nil => rfl
      | cons a ws => exact absurd ⟨a, List.mem_toFinset.mpr (hw' ▸ List.mem_cons_self)⟩ hA
    rw [hw'nil]
    obtain ⟨a₀⟩ := ‹Nonempty α›
    let f₀ : Unit ↪ ℕ := ⟨fun _ ↦ 0, fun _ _ _ ↦ rfl⟩
    let f₁ : Unit ↪ α := ⟨fun _ ↦ a₀, fun _ _ _ ↦ rfl⟩
    have h1 := quotientComplexity_sqrt_downClosure_map f₀ ([] : List Unit)
    have h2 := quotientComplexity_sqrt_downClosure_map f₁ ([] : List Unit)
    simp only [List.map_nil] at h1 h2
    rw [h1, ← h2]
    exact quotientComplexity_sqrt_downClosure_le_alphaOn (Nat.zero_le n)

/-- Proposition (`main.tex:501-524`), part 1 (fixed alphabet): `alphaOn α n ≤ alphaOn α (n + 1)`. -/
theorem alphaOn_mono (α : Type*) (n : ℕ) : alphaOn α n ≤ alphaOn α (n + 1) := by
  rcases exists_word_attaining_alphaOn α n with ⟨w, hw, hEq⟩
  rw [← hEq]
  exact quotientComplexity_sqrt_downClosure_le_alphaOn (Nat.le_succ_of_le hw)

/-- Proposition (`main.tex:501-524`), part 1: `α(n) ≤ α(n + 1)`. -/
theorem alpha_mono (n : ℕ) : alpha n ≤ alpha (n + 1) :=
  alphaOn_mono ℕ n

/-- Every element of a list of natural numbers is bounded by `w.foldr max 0`. -/
private theorem le_foldr_max (w : List ℕ) : ∀ x ∈ w, x ≤ w.foldr max 0 := by
  induction w with
  | nil => intro x hx; cases hx
  | cons a ws ih =>
    intro x hx
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_max_left _ _
    · exact (ih x hx').trans (le_max_right _ _)

/-- Proposition (`main.tex:501-524`), part 2: `α(n) < α(n + 2)` for all `n : ℕ`. -/
theorem alpha_lt_add_two (n : ℕ) : alpha n < alpha (n + 2) := by
  rcases exists_word_attaining_alphaOn ℕ n with ⟨w, hw, hEq⟩
  let c : ℕ := w.foldr max 0 + 1
  have hc : c ∉ w := fun hmem ↦ by
    have := le_foldr_max w c hmem
    omega
  rcases exists_append_two_lt_quotientComplexity_sqrt w c hc with ⟨v, hv_len, hlt⟩
  change alphaOn ℕ n < alphaOn ℕ (n + 2)
  rw [← hEq]
  exact hlt.trans_le (quotientComplexity_sqrt_downClosure_le_alphaOn (by omega))

/-- Deleting two distinct letters `a ≠ b` reduces word length by `w.count a + w.count b`. -/
private theorem length_filter_ne_two [DecidableEq α] (w : List α) {a b : α} (hab : a ≠ b) :
    (w.filter (fun x ↦ decide (x ≠ a ∧ x ≠ b))).length + w.count a + w.count b = w.length := by
  induction w with
  | nil => simp
  | cons d ws ih =>
    by_cases hda : d = a
    · subst hda
      have hfilt : ((d :: ws).filter (fun x ↦ decide (x ≠ d ∧ x ≠ b))).length =
          (ws.filter (fun x ↦ decide (x ≠ d ∧ x ≠ b))).length := by
        simp
      rw [hfilt, List.count_cons_self, List.count_cons_of_ne hab, List.length_cons]
      omega
    · by_cases hdb : d = b
      · subst hdb
        have hfilt : ((d :: ws).filter (fun x ↦ decide (x ≠ a ∧ x ≠ d))).length =
            (ws.filter (fun x ↦ decide (x ≠ a ∧ x ≠ d))).length := by
          simp
        rw [hfilt, List.count_cons_of_ne (Ne.symm hab), List.count_cons_self, List.length_cons]
        omega
      · have hfilt : ((d :: ws).filter (fun x ↦ decide (x ≠ a ∧ x ≠ b))).length =
            (ws.filter (fun x ↦ decide (x ≠ a ∧ x ≠ b))).length + 1 := by
          simp [hda, hdb]
        rw [hfilt, List.count_cons_of_ne hda, List.count_cons_of_ne hdb, List.length_cons]
        omega

/-- Corollary (`main.tex:526-534`): if a word `w` of length `n + 2` over any nonempty alphabet `α`
has two distinct letters each occurring exactly once, then `κ(√(↓(w))) < α(n + 2)`. -/
theorem quotientComplexity_sqrt_lt_alpha_of_two_unique [Nonempty α] [DecidableEq α]
    {w : List α} {n : ℕ} (hlen : w.length = n + 2) {a b : α} (hab : a ≠ b)
    (ha : w.count a = 1) (hb : w.count b = 1) :
    quotientComplexity (sqrtLang (downClosure ({w} : Language α))) < alpha (n + 2) := by
  let p : α → Bool := fun x ↦ decide (x ≠ a ∧ x ≠ b)
  let w' := w.filter p
  have heq : sqrtLang (downClosure ({w'} : Language α)) =
      sqrtLang (downClosure ({w} : Language α)) :=
    sqrt_downClosure_filter_of_count_le_one w p fun c hpc ↦ by
      simp only [p, decide_eq_false_iff_not, not_and_or, not_not] at hpc
      rcases hpc with rfl | rfl <;> omega
  have hlen' : w'.length = n := by
    have := length_filter_ne_two w hab
    change w'.length + w.count a + w.count b = w.length at this
    omega
  rw [← heq]
  exact (quotientComplexity_sqrt_downClosure_le_alpha (le_of_eq hlen')).trans_lt
    (alpha_lt_add_two n)

/-- Fixed-alphabet version of Corollary (`main.tex:526-534`): requires no extra cardinality
assumption on `α` since `a` itself is fresh for `w'`. -/
theorem quotientComplexity_sqrt_lt_alphaOn_of_two_unique [DecidableEq α]
    {w : List α} {n : ℕ} (hlen : w.length = n + 2) {a b : α} (hab : a ≠ b)
    (ha : w.count a = 1) (hb : w.count b = 1) :
    quotientComplexity (sqrtLang (downClosure ({w} : Language α))) < alphaOn α (n + 2) := by
  let p : α → Bool := fun x ↦ decide (x ≠ a ∧ x ≠ b)
  let w' := w.filter p
  have heq : sqrtLang (downClosure ({w'} : Language α)) =
      sqrtLang (downClosure ({w} : Language α)) :=
    sqrt_downClosure_filter_of_count_le_one w p fun c hpc ↦ by
      simp only [p, decide_eq_false_iff_not, not_and_or, not_not] at hpc
      rcases hpc with rfl | rfl <;> omega
  have hlen' : w'.length = n := by
    have := length_filter_ne_two w hab
    change w'.length + w.count a + w.count b = w.length at this
    omega
  have ha_not : a ∉ w' := fun h ↦ by
    have := (List.mem_filter.mp h).2
    simp [p] at this
  rcases exists_append_two_lt_quotientComplexity_sqrt w' a ha_not with ⟨v, hv_len, hlt⟩
  rw [← heq]
  exact hlt.trans_le (quotientComplexity_sqrt_downClosure_le_alphaOn (by omega))

/-! ### Conjecture on `U_n` (`main.tex:537-550`) -/

/-- `c(n) = ⌈n / 3⌉` (`main.tex:537`). -/
def ceilDivThree (n : ℕ) : ℕ :=
  (n + 2) / 3

/-- The conjectured extremal word `U_n = V_{c(n)} V_{c(n)} V_{n - 2 c(n)}` (`main.tex:537`). -/
def wordU (n : ℕ) : List ℕ :=
  let c := ceilDivThree n
  List.range c ++ List.range c ++ List.range (n - 2 * c)

/-- For `n ≥ 2`, `2 * c(n) ≤ n` and `|U_n| = n`. -/
theorem length_wordU {n : ℕ} (hn : 2 ≤ n) : (wordU n).length = n := by
  simp only [wordU, ceilDivThree, List.length_append, List.length_range]
  omega

/-- Concrete sanity checks from `main.tex:537`: `U_7 = abcabca` and `U_11 = abcdabcdabc`. -/
theorem example_wordU :
    wordU 7 = [0, 1, 2, 0, 1, 2, 0] ∧ wordU 11 = [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2] := by
  decide

/-- Open Conjecture (`main.tex:539-544`, stated purely as a `Prop` — never an axiom):
for all `n ≥ 2`, `κ(√(↓(U_n))) = α(n) ≤ c(n)^2 - c(n) + 3`.
(Note: at `n = 1`, `c(1) = 1` gives `n - 2 c(1) = -1`, while `α(1) = 2 ≤ 1^2 - 1 + 3 = 3`.) -/
def sqrtDownClosureConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    quotientComplexity (sqrtLang (downClosure ({wordU n} : Language ℕ))) = alpha n ∧
      alpha n ≤ (ceilDivThree n) ^ 2 - ceilDivThree n + 3

end Papers.arxiv_2407_10355

end
