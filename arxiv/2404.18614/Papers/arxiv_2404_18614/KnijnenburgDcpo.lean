module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jean Goubault-Larrecq,
"A Few Projective Classes of (Non-Hausdorff) Topological Spaces",
arXiv:2404.18614 (v2), https://arxiv.org/abs/2404.18614v2.
Original paper copyright (c) 2024 Jean Goubault-Larrecq (with Open Access CC-BY notice applied
by the author), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2404_18614.ProjectiveClasses
public import PaperLib.Topology.Order.ScottLawson

/-!
# Knijnenburg's Algebraic DCPO

This module constructs Knijnenburg's algebraic dcpo $X$ from Section 5
of Jean Goubault-Larrecq, *A Few Projective Classes of (Non-Hausdorff) Topological Spaces*
(`arXiv:2404.18614v2`), proves that its Scott topology is sober (`QuasiSober` and `T0Space`), and
shows that it fails to be Keimel--Lawson weakly Hausdorff because every Scott-open neighborhood of
$a_\omega$ intersects every Scott-open neighborhood of $b_\omega$.

## Main declarations

- `Papers.arxiv_2404_18614.KnijnenburgElem`: elements $a_n, b_n$
  ($n \in \mathbb{N} \cup \{\omega\}$) and $c_n$ ($n \in \mathbb{N}$) of Knijnenburg's dcpo $X$,
  equipped with its `PartialOrder`, `Order.IsDirectedComplete`, and `Order.IsContinuousPreorder`
  instances.
- `Papers.arxiv_2404_18614.sober_knijnenburg`: `Topology.WithScott KnijnenburgElem` is sober
  (`QuasiSober` and `T0Space`).
- `Papers.arxiv_2404_18614.not_weaklyHausdorffSpace_knijnenburg`:
  `Topology.WithScott KnijnenburgElem` is not Keimel--Lawson weakly Hausdorff.

## Source correspondence

- `projlim.tex` (`arXiv:2404.18614v2`), Section 5:
  `\label{exa:knijnenburg}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_18614

open CategoryTheory CategoryTheory.Limits Filter Function Opposite Set TopologicalSpace Topology
  PaperLib.TopologicalSpace

/-! ### 1. Knijnenburg's Algebraic DCPO -/

/-- Elements of Knijnenburg's dcpo $X$: $a_n, b_n$ for $n \in \mathbb{N} \cup \{\omega\}$
(`WithTop ℕ`) and $c_n$ for $n \in \mathbb{N}$, all pairwise distinct. -/
inductive KnijnenburgElem : Type where
  | a (n : WithTop ℕ) : KnijnenburgElem
  | b (n : WithTop ℕ) : KnijnenburgElem
  | c (n : ℕ) : KnijnenburgElem
  deriving DecidableEq

namespace KnijnenburgElem

/-- Partial order relation on `KnijnenburgElem`: $a_m \le a_n$, $b_m \le b_n$, $a_m \le c_n$, and
$b_m \le c_n$ for $m \le n$, with $c_n$ pairwise incomparable. -/
def le : KnijnenburgElem → KnijnenburgElem → Prop
  | a m, a n => m ≤ n
  | b m, b n => m ≤ n
  | a m, c n => m ≤ (n : WithTop ℕ)
  | b m, c n => m ≤ (n : WithTop ℕ)
  | c m, c n => m = n
  | _, _ => False

instance instLE : LE KnijnenburgElem := ⟨le⟩

@[simp] theorem a_le_a_iff {m n : WithTop ℕ} : a m ≤ a n ↔ m ≤ n := Iff.rfl
@[simp] theorem b_le_b_iff {m n : WithTop ℕ} : b m ≤ b n ↔ m ≤ n := Iff.rfl
@[simp] theorem a_le_c_iff {m : WithTop ℕ} {n : ℕ} : a m ≤ c n ↔ m ≤ (n : WithTop ℕ) := Iff.rfl
@[simp] theorem b_le_c_iff {m : WithTop ℕ} {n : ℕ} : b m ≤ c n ↔ m ≤ (n : WithTop ℕ) := Iff.rfl
@[simp] theorem c_le_c_iff {m n : ℕ} : c m ≤ c n ↔ m = n := Iff.rfl
@[simp] theorem not_a_le_b (m n : WithTop ℕ) : ¬ a m ≤ b n := not_false
@[simp] theorem not_b_le_a (m n : WithTop ℕ) : ¬ b m ≤ a n := not_false
@[simp] theorem not_c_le_a (m : ℕ) (n : WithTop ℕ) : ¬ c m ≤ a n := not_false
@[simp] theorem not_c_le_b (m : ℕ) (n : WithTop ℕ) : ¬ c m ≤ b n := not_false

instance instPartialOrder : PartialOrder KnijnenburgElem where
  le := le
  le_refl x := by cases x <;> dsimp [le] <;> exact le_rfl
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> dsimp [le] at hxy hyz ⊢
    all_goals first | exact hyz ▸ hxy | exact le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> dsimp [le] at hxy hyx
    all_goals first | exact congrArg _ hxy | exact congrArg _ (le_antisymm hxy hyx)

/-- Nothing in `KnijnenburgElem` lies strictly above `c n`. -/
theorem eq_of_c_le {n : ℕ} {y : KnijnenburgElem} (h : c n ≤ y) : y = c n := by
  cases y <;> simp_all

/-- Any directed subset of `KnijnenburgElem` containing `c n` has `c n` as its least upper
bound. -/
theorem isLUB_of_c_mem {D : Set KnijnenburgElem} (hdir : DirectedOn (· ≤ ·) D) {n : ℕ}
    (hc : c n ∈ D) : IsLUB D (c n) := by
  refine ⟨fun d hd ↦ ?_, fun b hb ↦ hb hc⟩
  obtain ⟨w, _, hcw, hdw⟩ := hdir (c n) hc d hd
  rwa [eq_of_c_le hcw] at hdw

/-- Every nonempty directed subset of `KnijnenburgElem` admits a least upper bound (dcpo
property). -/
theorem exists_isLUB_of_directed {D : Set KnijnenburgElem} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) : ∃ u : KnijnenburgElem, IsLUB D u := by
  by_cases hc : ∃ n : ℕ, c n ∈ D
  · obtain ⟨n, hn⟩ := hc
    exact ⟨c n, isLUB_of_c_mem hdir hn⟩
  · push Not at hc
    by_cases ha : ∃ m : WithTop ℕ, a m ∈ D
    · obtain ⟨m₀, hm₀⟩ := ha
      have hsub_a : ∀ d ∈ D, ∃ m : WithTop ℕ, d = a m := by
        intro d hd
        obtain ⟨w, _, ha₀w, hdw⟩ := hdir (a m₀) hm₀ d hd
        cases w with
        | c k => exact False.elim (hc k ‹c k ∈ D›)
        | a kw =>
          cases d with
          | a kd => exact ⟨kd, rfl⟩
          | b _ => exact False.elim hdw
          | c k => exact False.elim (hc k hd)
        | b _ => exact False.elim ha₀w
      let S : Set (WithTop ℕ) := {m : WithTop ℕ | a m ∈ D}
      have hSne : S.Nonempty := ⟨m₀, hm₀⟩
      refine ⟨a (sSup S), ⟨fun d hd ↦ ?_, fun b hb ↦ ?_⟩⟩
      · obtain ⟨m, rfl⟩ := hsub_a d hd
        exact a_le_a_iff.mpr (le_sSup hd)
      · cases b with
        | b _ => exact False.elim (hb hm₀)
        | a mb =>
          refine a_le_a_iff.mpr (sSup_le fun m hm ↦ ?_)
          exact a_le_a_iff.mp (hb hm)
        | c k =>
          refine a_le_c_iff.mpr (sSup_le fun m hm ↦ ?_)
          exact a_le_c_iff.mp (hb hm)
    · push Not at ha
      obtain ⟨d₀, hd₀⟩ := hne
      have hd₀_b : ∃ m₀ : WithTop ℕ, d₀ = b m₀ := by
        cases d₀ with
        | a m => exact False.elim (ha m hd₀)
        | b m => exact ⟨m, rfl⟩
        | c n => exact False.elim (hc n hd₀)
      obtain ⟨m₀, rfl⟩ := hd₀_b
      have hsub_b : ∀ d ∈ D, ∃ m : WithTop ℕ, d = b m := by
        intro d hd
        cases d with
        | a m => exact False.elim (ha m hd)
        | b m => exact ⟨m, rfl⟩
        | c n => exact False.elim (hc n hd)
      let S : Set (WithTop ℕ) := {m : WithTop ℕ | b m ∈ D}
      refine ⟨b (sSup S), ⟨fun d hd ↦ ?_, fun u hu ↦ ?_⟩⟩
      · obtain ⟨m, rfl⟩ := hsub_b d hd
        exact b_le_b_iff.mpr (le_sSup hd)
      · cases u with
        | a _ => exact False.elim (hu hd₀)
        | b mu =>
          refine b_le_b_iff.mpr (sSup_le fun m hm ↦ ?_)
          exact b_le_b_iff.mp (hu hm)
        | c k =>
          refine b_le_c_iff.mpr (sSup_le fun m hm ↦ ?_)
          exact b_le_c_iff.mp (hu hm)

instance instIsDirectedComplete : Order.IsDirectedComplete KnijnenburgElem where
  exists_isLUB _ hne hdir := exists_isLUB_of_directed hne hdir

/-- Every element of `KnijnenburgElem` other than `a ⊤` and `b ⊤` is compact (way-below itself). -/
theorem isCompactElement_of_ne_top {x : KnijnenburgElem} (ha : x ≠ a ⊤) (hb : x ≠ b ⊤) :
    IsCompactElement x := by
  intro D u hne hdir hlub hxu
  by_cases hc : ∃ k : ℕ, c k ∈ D
  · obtain ⟨k, hkD⟩ := hc
    have hueq : u = c k := hlub.unique (isLUB_of_c_mem hdir hkD)
    rw [hueq] at hxu
    exact ⟨c k, hkD, hxu⟩
  · push Not at hc
    cases x with
    | c n =>
      have hu_eq : u = c n := eq_of_c_le hxu
      subst hu_eq
      obtain ⟨d₀, hd₀⟩ := hne
      exfalso
      cases d₀ with
      | c k => exact hc k hd₀
      | a m₀ =>
        have hsub_a : ∀ d ∈ D, ∃ m : WithTop ℕ, d = a m := by
          intro d hd
          obtain ⟨w, _, ha₀w, hdw⟩ := hdir (a m₀) hd₀ d hd
          cases w with
          | c k => exact False.elim (hc k ‹c k ∈ D›)
          | a _ =>
            cases d with
            | a md => exact ⟨md, rfl⟩
            | b _ => exact False.elim hdw
            | c k => exact False.elim (hc k hd)
          | b _ => exact False.elim ha₀w
        have hle := hlub.2 fun d hd ↦ by
          obtain ⟨m, rfl⟩ := hsub_a d hd
          exact a_le_a_iff.mpr (le_top : m ≤ ⊤)
        exact not_c_le_a n ⊤ hle
      | b m₀ =>
        have hsub_b : ∀ d ∈ D, ∃ m : WithTop ℕ, d = b m := by
          intro d hd
          obtain ⟨w, _, hb₀w, hdw⟩ := hdir (b m₀) hd₀ d hd
          cases w with
          | c k => exact False.elim (hc k ‹c k ∈ D›)
          | b _ =>
            cases d with
            | b md => exact ⟨md, rfl⟩
            | a _ => exact False.elim hdw
            | c k => exact False.elim (hc k hd)
          | a _ => exact False.elim hb₀w
        have hle := hlub.2 fun d hd ↦ by
          obtain ⟨m, rfl⟩ := hsub_b d hd
          exact b_le_b_iff.mpr (le_top : m ≤ ⊤)
        exact not_c_le_b n ⊤ hle
    | a m =>
      cases m with
      | top => exact False.elim (ha rfl)
      | coe n =>
        obtain ⟨d₀, hd₀⟩ := hne
        cases d₀ with
        | c k => exact False.elim (hc k hd₀)
        | b m₀ =>
          exfalso
          have hsub_b : ∀ d ∈ D, ∃ m : WithTop ℕ, d = b m := by
            intro d hd
            obtain ⟨w, _, hb₀w, hdw⟩ := hdir (b m₀) hd₀ d hd
            cases w with
            | c k => exact False.elim (hc k ‹c k ∈ D›)
            | b _ =>
              cases d with
              | b md => exact ⟨md, rfl⟩
              | a _ => exact False.elim hdw
              | c k => exact False.elim (hc k hd)
            | a _ => exact False.elim hb₀w
          have hle := hlub.2 fun d hd ↦ by
            obtain ⟨m, rfl⟩ := hsub_b d hd
            exact b_le_b_iff.mpr (le_top : m ≤ ⊤)
          exact not_a_le_b (n : WithTop ℕ) ⊤ (le_trans hxu hle)
        | a m₀ =>
          have hsub_a : ∀ d ∈ D, ∃ md : WithTop ℕ, d = a md := by
            intro d hd
            obtain ⟨w, _, ha₀w, hdw⟩ := hdir (a m₀) hd₀ d hd
            cases w with
            | c k => exact False.elim (hc k ‹c k ∈ D›)
            | b _ => exact False.elim ha₀w
            | a _ =>
              cases d with
              | b _ => exact False.elim hdw
              | c k => exact False.elim (hc k hd)
              | a md => exact ⟨md, rfl⟩
          have hu_le_top : u ≤ a ⊤ := hlub.2 fun d hd ↦ by
            obtain ⟨md, rfl⟩ := hsub_a d hd
            exact a_le_a_iff.mpr (le_top : md ≤ ⊤)
          cases hu_eq : u with
          | b _ => rw [hu_eq] at hu_le_top; exact False.elim hu_le_top
          | c _ => rw [hu_eq] at hu_le_top; exact False.elim hu_le_top
          | a mu =>
            rw [hu_eq, a_le_a_iff] at hxu
            cases mu with
            | top =>
              by_contra hnone
              push Not at hnone
              have hbound : ∀ d ∈ D, d ≤ a (n : WithTop ℕ) := by
                intro d hd
                obtain ⟨md, rfl⟩ := hsub_a d hd
                have hnot := hnone (a md) hd
                rw [a_le_a_iff] at hnot ⊢
                exact le_of_not_ge hnot
              have hle := hlub.2 hbound
              rw [hu_eq, a_le_a_iff] at hle
              exact not_top_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top n))
            | coe k =>
              have hnk : n ≤ k := WithTop.coe_le_coe.mp hxu
              cases k with
              | zero =>
                have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnk
                subst hn0
                refine ⟨a m₀, hd₀, a_le_a_iff.mpr (bot_le : (⊥ : WithTop ℕ) ≤ m₀)⟩
              | succ k' =>
                by_contra hnone
                push Not at hnone
                have hbound : ∀ d ∈ D, d ≤ a (k' : WithTop ℕ) := by
                  intro d hd
                  obtain ⟨md, rfl⟩ := hsub_a d hd
                  have hmd_le : md ≤ ((k' + 1 : ℕ) : WithTop ℕ) := by
                    have hle := hlub.1 hd
                    rw [hu_eq, a_le_a_iff] at hle
                    exact hle
                  have hnot : ¬ (n : WithTop ℕ) ≤ md := by
                    have h1 := hnone (a md) hd
                    rwa [a_le_a_iff] at h1
                  cases md with
                  | top =>
                    exact False.elim (not_top_lt (lt_of_le_of_lt hmd_le (WithTop.coe_lt_top _)))
                  | coe d' =>
                    rw [a_le_a_iff]
                    have hd'_le : d' ≤ k' + 1 := WithTop.coe_le_coe.mp hmd_le
                    have hd'_lt : d' < n :=
                      not_le.mp fun hnd' ↦ hnot (WithTop.coe_le_coe.mpr hnd')
                    have hdk : d' ≤ k' := by omega
                    exact WithTop.coe_le_coe.mpr hdk
                have hle := hlub.2 hbound
                rw [hu_eq, a_le_a_iff] at hle
                have hle' : k' + 1 ≤ k' := WithTop.coe_le_coe.mp hle
                omega
    | b m =>
      cases m with
      | top => exact False.elim (hb rfl)
      | coe n =>
        obtain ⟨d₀, hd₀⟩ := hne
        cases d₀ with
        | c k => exact False.elim (hc k hd₀)
        | a m₀ =>
          exfalso
          have hsub_a : ∀ d ∈ D, ∃ m : WithTop ℕ, d = a m := by
            intro d hd
            obtain ⟨w, _, ha₀w, hdw⟩ := hdir (a m₀) hd₀ d hd
            cases w with
            | c k => exact False.elim (hc k ‹c k ∈ D›)
            | a _ =>
              cases d with
              | a md => exact ⟨md, rfl⟩
              | b _ => exact False.elim hdw
              | c k => exact False.elim (hc k hd)
            | b _ => exact False.elim ha₀w
          have hle := hlub.2 fun d hd ↦ by
            obtain ⟨m, rfl⟩ := hsub_a d hd
            exact a_le_a_iff.mpr (le_top : m ≤ ⊤)
          exact not_b_le_a (n : WithTop ℕ) ⊤ (le_trans hxu hle)
        | b m₀ =>
          have hsub_b : ∀ d ∈ D, ∃ md : WithTop ℕ, d = b md := by
            intro d hd
            obtain ⟨w, _, hb₀w, hdw⟩ := hdir (b m₀) hd₀ d hd
            cases w with
            | c k => exact False.elim (hc k ‹c k ∈ D›)
            | a _ => exact False.elim hb₀w
            | b _ =>
              cases d with
              | a _ => exact False.elim hdw
              | c k => exact False.elim (hc k hd)
              | b md => exact ⟨md, rfl⟩
          have hu_le_top : u ≤ b ⊤ := hlub.2 fun d hd ↦ by
            obtain ⟨md, rfl⟩ := hsub_b d hd
            exact b_le_b_iff.mpr (le_top : md ≤ ⊤)
          cases hu_eq : u with
          | a _ => rw [hu_eq] at hu_le_top; exact False.elim hu_le_top
          | c _ => rw [hu_eq] at hu_le_top; exact False.elim hu_le_top
          | b mu =>
            rw [hu_eq, b_le_b_iff] at hxu
            cases mu with
            | top =>
              by_contra hnone
              push Not at hnone
              have hbound : ∀ d ∈ D, d ≤ b (n : WithTop ℕ) := by
                intro d hd
                obtain ⟨md, rfl⟩ := hsub_b d hd
                have hnot := hnone (b md) hd
                rw [b_le_b_iff] at hnot ⊢
                exact le_of_not_ge hnot
              have hle := hlub.2 hbound
              rw [hu_eq, b_le_b_iff] at hle
              exact not_top_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top n))
            | coe k =>
              have hnk : n ≤ k := WithTop.coe_le_coe.mp hxu
              cases k with
              | zero =>
                have hn0 : n = 0 := Nat.eq_zero_of_le_zero hnk
                subst hn0
                refine ⟨b m₀, hd₀, b_le_b_iff.mpr (bot_le : (⊥ : WithTop ℕ) ≤ m₀)⟩
              | succ k' =>
                by_contra hnone
                push Not at hnone
                have hbound : ∀ d ∈ D, d ≤ b (k' : WithTop ℕ) := by
                  intro d hd
                  obtain ⟨md, rfl⟩ := hsub_b d hd
                  have hmd_le : md ≤ ((k' + 1 : ℕ) : WithTop ℕ) := by
                    have hle := hlub.1 hd
                    rw [hu_eq, b_le_b_iff] at hle
                    exact hle
                  have hnot : ¬ (n : WithTop ℕ) ≤ md := by
                    have h1 := hnone (b md) hd
                    rwa [b_le_b_iff] at h1
                  cases md with
                  | top =>
                    exact False.elim (not_top_lt (lt_of_le_of_lt hmd_le (WithTop.coe_lt_top _)))
                  | coe d' =>
                    rw [b_le_b_iff]
                    have hd'_le : d' ≤ k' + 1 := WithTop.coe_le_coe.mp hmd_le
                    have hd'_lt : d' < n :=
                      not_le.mp fun hnd' ↦ hnot (WithTop.coe_le_coe.mpr hnd')
                    have hdk : d' ≤ k' := by omega
                    exact WithTop.coe_le_coe.mpr hdk
                have hle := hlub.2 hbound
                rw [hu_eq, b_le_b_iff] at hle
                have hle' : k' + 1 ≤ k' := WithTop.coe_le_coe.mp hle
                omega

/-- Transport of `Order.WayBelow` across `WithScott.toScott`. -/
theorem wayBelow_withScott_iff {P : Type*} [Preorder P] {a b : P} :
    Order.WayBelow (WithScott.toScott a) (WithScott.toScott b) ↔ Order.WayBelow a b := by
  simp only [Order.wayBelow_iff]
  refine ⟨fun h D u hDne hDdir hlub hbu ↦ ?_, fun h D u hDne hDdir hlub hbu ↦ ?_⟩
  · obtain ⟨y, ⟨d, hdD, hyd⟩, had⟩ := h (WithScott.toScott u) (hDne.image WithScott.toScott)
      (directedOn_image.mpr (hDdir.mono fun _ _ h' ↦ h'))
      ⟨fun _ ⟨z, hz, hzy⟩ ↦ hzy ▸ hlub.1 hz,
        fun b' hb' ↦ hlub.2 fun z hz ↦ hb' ⟨z, hz, rfl⟩⟩
      hbu
    have hdeq : WithScott.ofScott y = d := by rw [← hyd, WithScott.ofScott_toScott]
    exact ⟨d, hdD, hdeq ▸ had⟩
  · obtain ⟨y, ⟨d, hdD, hyd⟩, had⟩ := h (WithScott.ofScott u) (hDne.image WithScott.ofScott)
      (directedOn_image.mpr (hDdir.mono fun _ _ h' ↦ h'))
      ⟨fun _ ⟨z, hz, hzy⟩ ↦ hzy ▸ hlub.1 hz,
        fun b' hb' ↦ hlub.2 fun z hz ↦ hb' ⟨z, hz, rfl⟩⟩
      hbu
    have hdeq : WithScott.toScott y = d := by rw [← hyd, WithScott.toScott_ofScott]
    exact ⟨d, hdD, hdeq ▸ had⟩

/-- `KnijnenburgElem` is a continuous poset (in fact an algebraic dcpo). -/
instance instIsContinuousPreorder : Order.IsContinuousPreorder KnijnenburgElem := by
  rw [Order.isContinuousPreorder_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hxa : x = a ⊤
    · subst hxa
      exact ⟨a ((0 : ℕ) : WithTop ℕ),
        (isCompactElement_of_ne_top (by simp) (by simp)).wayBelow_of_le (a_le_a_iff.mpr le_top)⟩
    · by_cases hxb : x = b ⊤
      · subst hxb
        exact ⟨b ((0 : ℕ) : WithTop ℕ),
          (isCompactElement_of_ne_top (by simp) (by simp)).wayBelow_of_le (b_le_b_iff.mpr le_top)⟩
      · exact ⟨x, isCompactElement_of_ne_top hxa hxb⟩
  · by_cases hxa : x = a ⊤
    · subst hxa
      rintro y₁ hy₁ y₂ hy₂
      have hy₁' := hy₁.le_of_preorder
      have hy₂' := hy₂.le_of_preorder
      cases y₁ with
      | b _ | c _ => exact False.elim hy₁'
      | a m₁ =>
        cases y₂ with
        | b _ | c _ => exact False.elim hy₂'
        | a m₂ =>
          exact ⟨a (max m₁ m₂), max_rec' (fun m ↦ Order.WayBelow (a m) (a ⊤)) hy₁ hy₂,
            a_le_a_iff.mpr (le_max_left m₁ m₂), a_le_a_iff.mpr (le_max_right m₁ m₂)⟩
    · by_cases hxb : x = b ⊤
      · subst hxb
        rintro y₁ hy₁ y₂ hy₂
        have hy₁' := hy₁.le_of_preorder
        have hy₂' := hy₂.le_of_preorder
        cases y₁ with
        | a _ | c _ => exact False.elim hy₁'
        | b m₁ =>
          cases y₂ with
          | a _ | c _ => exact False.elim hy₂'
          | b m₂ =>
            exact ⟨b (max m₁ m₂), max_rec' (fun m ↦ Order.WayBelow (b m) (b ⊤)) hy₁ hy₂,
              b_le_b_iff.mpr (le_max_left m₁ m₂), b_le_b_iff.mpr (le_max_right m₁ m₂)⟩
      · have hxcomp : Order.WayBelow x x := isCompactElement_of_ne_top hxa hxb
        rintro y₁ hy₁ y₂ hy₂
        exact ⟨x, hxcomp, hy₁.le_of_preorder, hy₂.le_of_preorder⟩
  · by_cases hxa : x = a ⊤
    · subst hxa
      refine ⟨fun _ hy ↦ hy.le_of_preorder, fun u hu ↦ ?_⟩
      cases u with
      | b _ =>
        exact False.elim (hu ((isCompactElement_of_ne_top (x := a ((0 : ℕ) : WithTop ℕ))
          (by simp) (by simp)).wayBelow_of_le (a_le_a_iff.mpr le_top)))
      | c n =>
        have hle : a ((n + 1 : ℕ) : WithTop ℕ) ≤ c n := hu
          ((isCompactElement_of_ne_top (x := a ((n + 1 : ℕ) : WithTop ℕ))
            (by simp) (by simp)).wayBelow_of_le (a_le_a_iff.mpr le_top))
        rw [a_le_c_iff] at hle
        have hle' : n + 1 ≤ n := WithTop.coe_le_coe.mp hle
        omega
      | a m =>
        cases m with
        | top => exact le_rfl
        | coe n =>
          have hle : a ((n + 1 : ℕ) : WithTop ℕ) ≤ a (n : WithTop ℕ) := hu
            ((isCompactElement_of_ne_top (x := a ((n + 1 : ℕ) : WithTop ℕ))
              (by simp) (by simp)).wayBelow_of_le (a_le_a_iff.mpr le_top))
          rw [a_le_a_iff] at hle
          have hle' : n + 1 ≤ n := WithTop.coe_le_coe.mp hle
          omega
    · by_cases hxb : x = b ⊤
      · subst hxb
        refine ⟨fun _ hy ↦ hy.le_of_preorder, fun u hu ↦ ?_⟩
        cases u with
        | a _ =>
          exact False.elim (hu ((isCompactElement_of_ne_top (x := b ((0 : ℕ) : WithTop ℕ))
            (by simp) (by simp)).wayBelow_of_le (b_le_b_iff.mpr le_top)))
        | c n =>
          have hle : b ((n + 1 : ℕ) : WithTop ℕ) ≤ c n := hu
            ((isCompactElement_of_ne_top (x := b ((n + 1 : ℕ) : WithTop ℕ))
              (by simp) (by simp)).wayBelow_of_le (b_le_b_iff.mpr le_top))
          rw [b_le_c_iff] at hle
          have hle' : n + 1 ≤ n := WithTop.coe_le_coe.mp hle
          omega
        | b m =>
          cases m with
          | top => exact le_rfl
          | coe n =>
            have hle : b ((n + 1 : ℕ) : WithTop ℕ) ≤ b (n : WithTop ℕ) := hu
              ((isCompactElement_of_ne_top (x := b ((n + 1 : ℕ) : WithTop ℕ))
                (by simp) (by simp)).wayBelow_of_le (b_le_b_iff.mpr le_top))
            rw [b_le_b_iff] at hle
            have hle' : n + 1 ≤ n := WithTop.coe_le_coe.mp hle
            omega
      · have hxcomp : Order.WayBelow x x := isCompactElement_of_ne_top hxa hxb
        exact ⟨fun _ hy ↦ hy.le_of_preorder, fun _ hu ↦ hu hxcomp⟩

instance instIsContinuousPreorderWithScott :
    Order.IsContinuousPreorder (WithScott KnijnenburgElem) := by
  have hcont := (Order.isContinuousPreorder_iff (P := KnijnenburgElem)).mp instIsContinuousPreorder
  rw [Order.isContinuousPreorder_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨y₀, hy₀⟩ := hcont.1 (WithScott.ofScott x)
    exact ⟨WithScott.toScott y₀, wayBelow_withScott_iff.mpr hy₀⟩
  · rintro y₁ hy₁ y₂ hy₂
    obtain ⟨w, hw, hy₁w, hy₂w⟩ := hcont.2.1 (WithScott.ofScott x) (WithScott.ofScott y₁)
      (wayBelow_withScott_iff.mp hy₁) (WithScott.ofScott y₂)
      (wayBelow_withScott_iff.mp hy₂)
    exact ⟨WithScott.toScott w, wayBelow_withScott_iff.mpr hw, hy₁w, hy₂w⟩
  · have hlub := hcont.2.2 (WithScott.ofScott x)
    refine ⟨fun y hy ↦ hlub.1 (wayBelow_withScott_iff.mp hy),
      fun b hb ↦ hlub.2 fun z hz ↦ hb (wayBelow_withScott_iff.mpr hz)⟩

/-- For every compact element `x ≠ a ⊤, b ⊤`, its principal upper set `↑x` is Scott-open in
`WithScott KnijnenburgElem`. -/
theorem isOpen_Ici_withScott_of_ne_top {x : KnijnenburgElem} (ha : x ≠ a ⊤) (hb : x ≠ b ⊤) :
    IsOpen (WithScott.toScott '' Ici x) := by
  have hxcomp : IsCompactElement (WithScott.toScott x) :=
    wayBelow_withScott_iff.mpr (isCompactElement_of_ne_top ha hb)
  have himg : WithScott.toScott '' Ici x = Ici (WithScott.toScott x) := by
    ext u
    simp only [mem_image, mem_Ici]
    exact ⟨fun ⟨y, hxy, hyu⟩ ↦ hyu ▸ hxy,
      fun hxu ↦ ⟨WithScott.ofScott u, hxu, WithScott.toScott_ofScott u⟩⟩
  rw [himg, ← Order.wayBelowIoi_eq_Ici_of_isCompactElement hxcomp]
  exact IsScott.isOpen_wayBelowIoi (WithScott.toScott x)

end KnijnenburgElem

/-- Knijnenburg's space `WithScott KnijnenburgElem` is sober (`QuasiSober` and `T0Space`). -/
theorem sober_knijnenburg :
    QuasiSober (WithScott KnijnenburgElem) ∧ T0Space (WithScott KnijnenburgElem) :=
  ⟨IsScott.quasiSober (WithScott KnijnenburgElem), inferInstance⟩

/-- Every Scott-open neighborhood of `a ⊤` in `WithScott KnijnenburgElem` contains `a (n : ℕ)` for
some `n : ℕ`. -/
theorem exists_a_nat_mem_of_isOpen_a_top {U : Set (WithScott KnijnenburgElem)}
    (hU : IsOpen U) (ha : WithScott.toScott (KnijnenburgElem.a ⊤) ∈ U) :
    ∃ n : ℕ, WithScott.toScott (KnijnenburgElem.a (n : WithTop ℕ)) ∈ U := by
  have hdis := ((IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
    (α := WithScott KnijnenburgElem) (D := univ)).mp hU).2
  rw [dirSupInaccOn_univ] at hdis
  let D : Set (WithScott KnijnenburgElem) :=
    range fun n : ℕ ↦ WithScott.toScott (KnijnenburgElem.a (n : WithTop ℕ))
  have hDne : D.Nonempty := ⟨WithScott.toScott (KnijnenburgElem.a ((0 : ℕ) : WithTop ℕ)), ⟨0, rfl⟩⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    refine ⟨WithScott.toScott (KnijnenburgElem.a ((max m n : ℕ) : WithTop ℕ)),
      ⟨max m n, rfl⟩, ?_, ?_⟩
    · exact KnijnenburgElem.a_le_a_iff.mpr (WithTop.coe_le_coe.mpr (le_max_left m n))
    · exact KnijnenburgElem.a_le_a_iff.mpr (WithTop.coe_le_coe.mpr (le_max_right m n))
  have hDlub : IsLUB D (WithScott.toScott (KnijnenburgElem.a ⊤)) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact KnijnenburgElem.a_le_a_iff.mpr le_top
    · intro u hu
      have hu' : KnijnenburgElem.a ((0 : ℕ) : WithTop ℕ) ≤ WithScott.ofScott u := hu ⟨0, rfl⟩
      cases hu_eq : WithScott.ofScott u with
      | b _ =>
        rw [hu_eq] at hu'
        exact False.elim hu'
      | c k =>
        have hk : KnijnenburgElem.a ((k + 1 : ℕ) : WithTop ℕ) ≤ WithScott.ofScott u :=
          hu ⟨k + 1, rfl⟩
        rw [hu_eq, KnijnenburgElem.a_le_c_iff] at hk
        have hk' : k + 1 ≤ k := WithTop.coe_le_coe.mp hk
        omega
      | a m =>
        cases m with
        | top =>
          exact (hu_eq ▸ le_rfl : KnijnenburgElem.a ⊤ ≤ WithScott.ofScott u)
        | coe k =>
          have hk : KnijnenburgElem.a ((k + 1 : ℕ) : WithTop ℕ) ≤ WithScott.ofScott u :=
            hu ⟨k + 1, rfl⟩
          rw [hu_eq, KnijnenburgElem.a_le_a_iff] at hk
          have hk' : k + 1 ≤ k := WithTop.coe_le_coe.mp hk
          omega
  obtain ⟨_, ⟨n, rfl⟩, hnU⟩ := hdis hDne hDdir hDlub ha
  exact ⟨n, hnU⟩

/-- Every Scott-open neighborhood of `b ⊤` in `WithScott KnijnenburgElem` contains `b (n : ℕ)` for
some `n : ℕ`. -/
theorem exists_b_nat_mem_of_isOpen_b_top {U : Set (WithScott KnijnenburgElem)}
    (hU : IsOpen U) (hb : WithScott.toScott (KnijnenburgElem.b ⊤) ∈ U) :
    ∃ n : ℕ, WithScott.toScott (KnijnenburgElem.b (n : WithTop ℕ)) ∈ U := by
  have hdis := ((IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
    (α := WithScott KnijnenburgElem) (D := univ)).mp hU).2
  rw [dirSupInaccOn_univ] at hdis
  let D : Set (WithScott KnijnenburgElem) :=
    range fun n : ℕ ↦ WithScott.toScott (KnijnenburgElem.b (n : WithTop ℕ))
  have hDne : D.Nonempty := ⟨WithScott.toScott (KnijnenburgElem.b ((0 : ℕ) : WithTop ℕ)), ⟨0, rfl⟩⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    refine ⟨WithScott.toScott (KnijnenburgElem.b ((max m n : ℕ) : WithTop ℕ)),
      ⟨max m n, rfl⟩, ?_, ?_⟩
    · exact KnijnenburgElem.b_le_b_iff.mpr (WithTop.coe_le_coe.mpr (le_max_left m n))
    · exact KnijnenburgElem.b_le_b_iff.mpr (WithTop.coe_le_coe.mpr (le_max_right m n))
  have hDlub : IsLUB D (WithScott.toScott (KnijnenburgElem.b ⊤)) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact KnijnenburgElem.b_le_b_iff.mpr le_top
    · intro u hu
      have hu' : KnijnenburgElem.b ((0 : ℕ) : WithTop ℕ) ≤ WithScott.ofScott u := hu ⟨0, rfl⟩
      cases hu_eq : WithScott.ofScott u with
      | a _ =>
        rw [hu_eq] at hu'
        exact False.elim hu'
      | c k =>
        have hk : KnijnenburgElem.b ((k + 1 : ℕ) : WithTop ℕ) ≤ WithScott.ofScott u :=
          hu ⟨k + 1, rfl⟩
        rw [hu_eq, KnijnenburgElem.b_le_c_iff] at hk
        have hk' : k + 1 ≤ k := WithTop.coe_le_coe.mp hk
        omega
      | b m =>
        cases m with
        | top =>
          exact (hu_eq ▸ le_rfl : KnijnenburgElem.b ⊤ ≤ WithScott.ofScott u)
        | coe k =>
          have hk : KnijnenburgElem.b ((k + 1 : ℕ) : WithTop ℕ) ≤ WithScott.ofScott u :=
            hu ⟨k + 1, rfl⟩
          rw [hu_eq, KnijnenburgElem.b_le_b_iff] at hk
          have hk' : k + 1 ≤ k := WithTop.coe_le_coe.mp hk
          omega
  obtain ⟨_, ⟨n, rfl⟩, hnU⟩ := hdis hDne hDdir hDlub hb
  exact ⟨n, hnU⟩

/-- Knijnenburg's space `WithScott KnijnenburgElem` is not Keimel--Lawson weakly Hausdorff. -/
theorem not_weaklyHausdorffSpace_knijnenburg :
    ¬ WeaklyHausdorffSpace (WithScott KnijnenburgElem) := by
  intro hkl
  let xa := WithScott.toScott (KnijnenburgElem.a ⊤)
  let xb := WithScott.toScott (KnijnenburgElem.b ⊤)
  have hdisj : nhdsKer ({xa} : Set (WithScott KnijnenburgElem)) ∩
      nhdsKer ({xb} : Set (WithScott KnijnenburgElem)) ⊆ ∅ := by
    rintro z ⟨hza, hzb⟩
    have hza_spec : z ⤳ xa := mem_nhdsKer_singleton.mp hza
    have hzb_spec : z ⤳ xb := mem_nhdsKer_singleton.mp hzb
    cases hz : WithScott.ofScott z with
    | a _ =>
      have hopen := KnijnenburgElem.isOpen_Ici_withScott_of_ne_top
        (x := KnijnenburgElem.b ((0 : ℕ) : WithTop ℕ)) (by simp) (by simp)
      obtain ⟨y, hy, hyz⟩ := (specializes_iff_forall_open.mp hzb_spec) _ hopen
        ⟨KnijnenburgElem.b ⊤, KnijnenburgElem.b_le_b_iff.mpr le_top, rfl⟩
      have hyeq : y = WithScott.ofScott z := WithScott.toScott.injective hyz
      rw [hyeq, hz] at hy
      exact hy
    | b _ =>
      have hopen := KnijnenburgElem.isOpen_Ici_withScott_of_ne_top
        (x := KnijnenburgElem.a ((0 : ℕ) : WithTop ℕ)) (by simp) (by simp)
      obtain ⟨y, hy, hyz⟩ := (specializes_iff_forall_open.mp hza_spec) _ hopen
        ⟨KnijnenburgElem.a ⊤, KnijnenburgElem.a_le_a_iff.mpr le_top, rfl⟩
      have hyeq : y = WithScott.ofScott z := WithScott.toScott.injective hyz
      rw [hyeq, hz] at hy
      exact hy
    | c n =>
      have hopen := KnijnenburgElem.isOpen_Ici_withScott_of_ne_top
        (x := KnijnenburgElem.a ((n + 1 : ℕ) : WithTop ℕ)) (by simp) (by simp)
      obtain ⟨y, hy, hyz⟩ := (specializes_iff_forall_open.mp hza_spec) _ hopen
        ⟨KnijnenburgElem.a ⊤, KnijnenburgElem.a_le_a_iff.mpr le_top, rfl⟩
      have hyeq : y = WithScott.ofScott z := WithScott.toScott.injective hyz
      rw [hyeq, hz, mem_Ici, KnijnenburgElem.a_le_c_iff] at hy
      have hy' : n + 1 ≤ n := WithTop.coe_le_coe.mp hy
      omega
  obtain ⟨U, V, hUo, hVo, haU, hbV, hUV⟩ :=
    (weaklyHausdorffSpace_iff_pointwise.mp hkl) xa xb isOpen_empty hdisj
  obtain ⟨n, hnU⟩ := exists_a_nat_mem_of_isOpen_a_top hUo haU
  obtain ⟨m, hmV⟩ := exists_b_nat_mem_of_isOpen_b_top hVo hbV
  let zc := WithScott.toScott (KnijnenburgElem.c (max n m))
  have hUup : IsUpperSet U :=
    ((IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (α := WithScott KnijnenburgElem) (D := univ)).mp hUo).1
  have hVup : IsUpperSet V :=
    ((IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (α := WithScott KnijnenburgElem) (D := univ)).mp hVo).1
  have hzcU : zc ∈ U := hUup
    (KnijnenburgElem.a_le_c_iff.mpr (WithTop.coe_le_coe.mpr (le_max_left n m))) hnU
  have hzcV : zc ∈ V := hVup
    (KnijnenburgElem.b_le_c_iff.mpr (WithTop.coe_le_coe.mpr (le_max_right n m))) hmV
  exact hUV ⟨hzcU, hzcV⟩

end Papers.arxiv_2404_18614
