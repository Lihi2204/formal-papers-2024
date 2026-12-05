module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Quentin Blomet and Paul Égré, "ST and TS as Product and Sum", arXiv:2401.03436 (2024-01-07),
https://arxiv.org/abs/2401.03436. Original paper copyright (c) 2024 Quentin Blomet and Paul
Égré, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2401_03436.Defs

/-!
# Characterization of $\mathsf{TS}$ as the Relative Sum of $\mathsf{LP}$ and $\mathsf{K}_3$

This module formalizes the relational-sum characterization of the Strong Kleene mixed-consequence
logic $\mathsf{TS}$: over an infinite supply of propositional variables, $\mathbb{TS}^+$ equals
the relative sum $\mathbb{LP}^+ \dag_V \mathbb{K}_3^+$ restricted to singleton formula sets
$V = \{\{\varphi\} : \varphi \in \mathcal{L}\}$. It also proves the finiteness counterexample
showing that `[Infinite α]` is sharp for the reverse inclusion.

## Main declarations

- `Papers.arxiv_2401_03436.midValuation`: constant valuation mapping every variable to `.mid`.
- `Papers.arxiv_2401_03436.eval_mid_ne_bot_and_ne_top`,
  `Papers.arxiv_2401_03436.eval_mid_ne_bot_of_exists`,
  `Papers.arxiv_2401_03436.eval_mid_ne_top_of_exists`: persistence of non-`.bot` and non-`.top`
  formula evaluations under `Papers.arxiv_2401_03436.midValuation`.
- `Papers.arxiv_2401_03436.tsValid_elim`,
  `Papers.arxiv_2401_03436.tsValid_iff_exists_eval_eq_bot_or_top`: characterization of
  $\mathsf{TS}$-validity via uniformly `.bot` premises or uniformly `.top` conclusions.
- `Papers.arxiv_2401_03436.tsValidSet_subset_relSum`,
  `Papers.arxiv_2401_03436.relSum_subset_tsValidSet`,
  `Papers.arxiv_2401_03436.tsValidSet_eq_relSum`: the main relational-sum identity
  `tsValidSet α = relSum (singletonInferences (SKFormula α)) (lpValidSet α) (k3ValidSet α)`.
- `Papers.arxiv_2401_03436.not_relSum_subset_tsValidSet_of_finite`,
  `Papers.arxiv_2401_03436.tsValidSet_eq_relSum_iff_infinite`: sharpness of `[Infinite α]`.
- `Papers.arxiv_2401_03436.tsValid_iff_lpValid_empty_or_k3Valid_empty`,
  `Papers.arxiv_2401_03436.tsValidSet_eq_lpAntitheoremSet_union_k3TheoremSet`: conceptualization of
  $\mathsf{TS}$ in terms of $\mathsf{LP}$-antitheorems and $\mathsf{K}_3$-theorems.

## Source correspondence

All anchors refer to `STTS.tex` (arXiv:2401.03436):

- Section 5 (`\label{sec:ts}`), Lemma (`\label{L2}`): `midValuation`,
  `eval_mid_ne_bot_and_ne_top`, `eval_mid_ne_bot_of_exists`, `eval_mid_ne_top_of_exists`.
- Section 5 (`\label{sec:ts}`), Lemma (`\label{Lem12}`): `tsValid_elim`,
  `tsValid_iff_exists_eval_eq_bot_or_top`.
- Section 3 (`\label{sec:relations}`), Theorem (`\label{thm:ts}`), and Section 5 (`\label{sec:ts}`),
  unlabelled main theorem: `tsValidSet_subset_relSum`, `relSum_subset_tsValidSet`,
  `tsValidSet_eq_relSum`.
- Section 5 (`\label{sec:ts}`), concluding prose on $\mathsf{K}_3$-theorems and
  $\mathsf{LP}$-antitheorems: `lpValid_empty_iff_exists_eval_eq_bot`,
  `k3Valid_empty_iff_exists_eval_eq_top`, `tsValid_iff_lpValid_empty_or_k3Valid_empty`,
  `tsValidSet_eq_lpAntitheoremSet_union_k3TheoremSet`,
  `isTrivialTheoremOrAntitheorem_of_lpValid_empty`,
  `isTrivialTheoremOrAntitheorem_of_k3Valid_empty`.
-/

@[expose] public section

namespace Papers.arxiv_2401_03436

section MiddleValuation
variable {α : Type*}

/-- The constant Strong Kleene valuation assigning `.mid` to every propositional variable. -/
def midValuation : α → KleeneThreeChain := fun _ ↦ .mid

lemma midValuation_def : (midValuation : α → KleeneThreeChain) = fun _ ↦ .mid := rfl

@[simp, grind =]
lemma midValuation_apply (p : α) : (midValuation : α → KleeneThreeChain) p = .mid := rfl

/-- Simultaneous middle-valuation lemma: for every formula `φ`, if some valuation evaluates `φ`
to a value distinct from `.bot`, then `midValuation` evaluates `φ` to a value distinct from
`.bot`; and if some valuation evaluates `φ` to a value distinct from `.top`, then `midValuation`
evaluates `φ` to a value distinct from `.top`. -/
theorem eval_mid_ne_bot_and_ne_top (φ : SKFormula α) :
    ((∃ v : α → KleeneThreeChain, φ.eval v ≠ .bot) → φ.eval midValuation ≠ .bot) ∧
    ((∃ v : α → KleeneThreeChain, φ.eval v ≠ .top) → φ.eval midValuation ≠ .top) := by
  induction φ with
  | var p => simp
  | top => simp
  | bot => simp
  | lambda => simp
  | neg φ ih =>
    simpa [kleeneThreeChain_inv_eq_bot_iff, kleeneThreeChain_inv_eq_top_iff] using ih.symm
  | or φ ψ ihφ ihψ =>
    constructor
    · rintro ⟨v, hv⟩
      simp only [SKFormula.eval_or, ne_eq, kleeneThreeChain_sup_eq_bot_iff, not_and_or] at hv ⊢
      exact hv.imp (fun h ↦ ihφ.1 ⟨v, h⟩) (fun h ↦ ihψ.1 ⟨v, h⟩)
    · rintro ⟨v, hv⟩
      simp only [SKFormula.eval_or, ne_eq, kleeneThreeChain_sup_eq_top_iff, not_or] at hv ⊢
      exact ⟨ihφ.2 ⟨v, hv.1⟩, ihψ.2 ⟨v, hv.2⟩⟩
  | and φ ψ ihφ ihψ =>
    constructor
    · rintro ⟨v, hv⟩
      simp only [SKFormula.eval_and, ne_eq, kleeneThreeChain_inf_eq_bot_iff, not_or] at hv ⊢
      exact ⟨ihφ.1 ⟨v, hv.1⟩, ihψ.1 ⟨v, hv.2⟩⟩
    · rintro ⟨v, hv⟩
      simp only [SKFormula.eval_and, ne_eq, kleeneThreeChain_inf_eq_top_iff, not_and_or] at hv ⊢
      exact hv.imp (fun h ↦ ihφ.2 ⟨v, h⟩) (fun h ↦ ihψ.2 ⟨v, h⟩)

/-- If `φ` evaluates to a non-`.bot` value under some valuation, then `φ` evaluates to a
non-`.bot` value under the constant `.mid` valuation. -/
theorem eval_mid_ne_bot_of_exists (φ : SKFormula α)
    (h : ∃ v : α → KleeneThreeChain, φ.eval v ≠ .bot) :
    φ.eval (fun _ ↦ .mid) ≠ .bot := by
  rw [← midValuation_def]
  exact (eval_mid_ne_bot_and_ne_top φ).1 h

/-- If `φ` evaluates to a non-`.top` value under some valuation, then `φ` evaluates to a
non-`.top` value under the constant `.mid` valuation. -/
theorem eval_mid_ne_top_of_exists (φ : SKFormula α)
    (h : ∃ v : α → KleeneThreeChain, φ.eval v ≠ .top) :
    φ.eval (fun _ ↦ .mid) ≠ .top := by
  rw [← midValuation_def]
  exact (eval_mid_ne_bot_and_ne_top φ).2 h

end MiddleValuation

section TSElimination
variable {α : Type*}

/-- If an inference `Γ ⇒ Δ` is $\mathsf{TS}$-valid, then either some premise `γ ∈ Γ` evaluates
to `.bot` under every valuation, or some conclusion `δ ∈ Δ` evaluates to `.top` under every
valuation. -/
theorem tsValid_elim {Γ Δ : Finset (SKFormula α)} (h : tsValid Γ Δ) :
    (∃ γ ∈ Γ, ∀ v : α → KleeneThreeChain, γ.eval v = .bot) ∨
    (∃ δ ∈ Δ, ∀ v : α → KleeneThreeChain, δ.eval v = .top) := by
  by_contra hnot
  push Not at hnot
  have hΓ : ∀ γ ∈ Γ, γ.eval midValuation ≠ .bot :=
    fun γ hγ ↦ (eval_mid_ne_bot_and_ne_top γ).1 (hnot.1 γ hγ)
  have hΔ : ∀ δ ∈ Δ, δ.eval midValuation ≠ .top :=
    fun δ hδ ↦ (eval_mid_ne_bot_and_ne_top δ).2 (hnot.2 δ hδ)
  obtain ⟨δ, hδ, htop⟩ :=
    (tsSatisfies_iff midValuation Γ Δ).mp ((tsValid_iff Γ Δ).mp h midValuation) hΓ
  exact hΔ δ hδ htop

/-- An inference `Γ ⇒ Δ` is $\mathsf{TS}$-valid if and only if either some premise `γ ∈ Γ`
evaluates to `.bot` under every valuation, or some conclusion `δ ∈ Δ` evaluates to `.top` under
every valuation. -/
theorem tsValid_iff_exists_eval_eq_bot_or_top (Γ Δ : Finset (SKFormula α)) :
    tsValid Γ Δ ↔
      (∃ γ ∈ Γ, ∀ v : α → KleeneThreeChain, γ.eval v = .bot) ∨
      (∃ δ ∈ Δ, ∀ v : α → KleeneThreeChain, δ.eval v = .top) := by
  constructor
  · exact tsValid_elim
  · rintro (⟨γ, hγ, hbot⟩ | ⟨δ, hδ, htop⟩)
    · rw [tsValid_iff]
      intro v
      rw [tsSatisfies_iff]
      intro hv
      exact absurd (hbot v) (hv γ hγ)
    · exact (tsValid_iff Γ Δ).mpr fun v ↦ (tsSatisfies_iff v Γ Δ).mpr fun _ ↦ ⟨δ, hδ, htop v⟩

/-- A finite set `Γ` is an $\mathsf{LP}$-antitheorem (`lpValid Γ ∅`) if and only if some
formula `γ ∈ Γ` evaluates to `.bot` under every valuation. -/
theorem lpValid_empty_iff_exists_eval_eq_bot (Γ : Finset (SKFormula α)) :
    lpValid Γ ∅ ↔ ∃ γ ∈ Γ, ∀ v : α → KleeneThreeChain, γ.eval v = .bot := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hΓ : ∀ γ ∈ Γ, γ.eval midValuation ≠ .bot :=
      fun γ hγ ↦ (eval_mid_ne_bot_and_ne_top γ).1 (hnot γ hγ)
    obtain ⟨δ, hδ, _⟩ :=
      (lpSatisfies_iff midValuation Γ ∅).mp ((lpValid_iff Γ ∅).mp h midValuation) hΓ
    simp at hδ
  · rintro ⟨γ, hγ, hbot⟩
    rw [lpValid_iff]
    intro v
    rw [lpSatisfies_iff]
    intro hv
    exact absurd (hbot v) (hv γ hγ)

/-- A finite set `Δ` is a $\mathsf{K}_3$-theorem (`k3Valid ∅ Δ`) if and only if some formula
`δ ∈ Δ` evaluates to `.top` under every valuation. -/
theorem k3Valid_empty_iff_exists_eval_eq_top (Δ : Finset (SKFormula α)) :
    k3Valid ∅ Δ ↔ ∃ δ ∈ Δ, ∀ v : α → KleeneThreeChain, δ.eval v = .top := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hΔ : ∀ δ ∈ Δ, δ.eval midValuation ≠ .top :=
      fun δ hδ ↦ (eval_mid_ne_bot_and_ne_top δ).2 (hnot δ hδ)
    obtain ⟨δ, hδ, htop⟩ :=
      (k3Satisfies_iff midValuation ∅ Δ).mp ((k3Valid_iff ∅ Δ).mp h midValuation) (by simp)
    exact hΔ δ hδ htop
  · rintro ⟨δ, hδ, htop⟩
    exact (k3Valid_iff ∅ Δ).mpr fun v ↦ (k3Satisfies_iff v ∅ Δ).mpr fun _ ↦ ⟨δ, hδ, htop v⟩

/-- Every $\mathsf{LP}$-antitheorem is a trivial antitheorem (some member is constant across
all valuations). -/
theorem isTrivialTheoremOrAntitheorem_of_lpValid_empty {Γ : Finset (SKFormula α)}
    (h : lpValid Γ ∅) : IsTrivialTheoremOrAntitheorem SKFormula.eval Γ := by
  obtain ⟨γ, hγ, hbot⟩ := (lpValid_empty_iff_exists_eval_eq_bot Γ).mp h
  rw [isTrivialTheoremOrAntitheorem_iff]
  exact ⟨γ, hγ, fun v₁ v₂ ↦ (hbot v₁).trans (hbot v₂).symm⟩

/-- Every $\mathsf{K}_3$-theorem is a trivial theorem (some member is constant across all
valuations). -/
theorem isTrivialTheoremOrAntitheorem_of_k3Valid_empty {Δ : Finset (SKFormula α)}
    (h : k3Valid ∅ Δ) : IsTrivialTheoremOrAntitheorem SKFormula.eval Δ := by
  obtain ⟨δ, hδ, htop⟩ := (k3Valid_empty_iff_exists_eval_eq_top Δ).mp h
  rw [isTrivialTheoremOrAntitheorem_iff]
  exact ⟨δ, hδ, fun v₁ v₂ ↦ (htop v₁).trans (htop v₂).symm⟩

/-- An inference `Γ ⇒ Δ` is $\mathsf{TS}$-valid if and only if `Γ` is an
$\mathsf{LP}$-antitheorem or `Δ` is a $\mathsf{K}_3$-theorem. -/
theorem tsValid_iff_lpValid_empty_or_k3Valid_empty (Γ Δ : Finset (SKFormula α)) :
    tsValid Γ Δ ↔ lpValid Γ ∅ ∨ k3Valid ∅ Δ := by
  rw [tsValid_iff_exists_eval_eq_bot_or_top, lpValid_empty_iff_exists_eval_eq_bot,
    k3Valid_empty_iff_exists_eval_eq_top]

/-- The set of $\mathsf{TS}$-valid inferences equals the union of $\mathsf{LP}$-antitheorem
inferences and $\mathsf{K}_3$-theorem inferences. -/
theorem tsValidSet_eq_lpAntitheoremSet_union_k3TheoremSet (α : Type*) :
    tsValidSet α = lpAntitheoremSet α ∪ k3TheoremSet α := by
  ext ⟨Γ, Δ⟩
  simp only [Set.mem_union, mem_tsValidSet_iff, mem_lpAntitheoremSet_iff, mem_k3TheoremSet_iff]
  exact tsValid_iff_lpValid_empty_or_k3Valid_empty Γ Δ

end TSElimination

section RelativeSum
variable {α : Type*}

/-- Every $\mathsf{TS}$-valid inference belongs to the relative sum of $\mathsf{LP}$-validity and
$\mathsf{K}_3$-validity over singleton intermediate formulas (for arbitrary variable types `α`). -/
theorem tsValidSet_subset_relSum :
    tsValidSet α ⊆
      relSum (singletonInferences (SKFormula α)) (lpValidSet α) (k3ValidSet α) := by
  rintro ⟨Γ, Δ⟩ hts
  rw [mem_tsValidSet_iff] at hts
  rw [mem_relSum_iff]
  intro Θ hΘ
  obtain ⟨φ, rfl⟩ := mem_singletonInferences_iff.mp hΘ
  rcases tsValid_elim hts with ⟨γ, hγ, hbot⟩ | ⟨δ, hδ, htop⟩
  · left
    rw [mem_lpValidSet_iff, lpValid_iff]
    intro v
    rw [lpSatisfies_iff]
    intro hv
    exact absurd (hbot v) (hv γ hγ)
  · right
    rw [mem_k3ValidSet_iff, k3Valid_iff]
    intro v
    rw [k3Satisfies_iff]
    intro _
    exact ⟨δ, hδ, htop v⟩

/-- Over an infinite supply of propositional variables, every inference in the relative sum of
$\mathsf{LP}$-validity and $\mathsf{K}_3$-validity over singleton intermediate formulas is
$\mathsf{TS}$-valid. -/
theorem relSum_subset_tsValidSet [Infinite α] :
    relSum (singletonInferences (SKFormula α)) (lpValidSet α) (k3ValidSet α) ⊆
      tsValidSet α := by
  rintro ⟨Γ, Δ⟩ hrel
  rw [mem_tsValidSet_iff]
  by_contra hnot
  rw [tsValid_iff] at hnot
  push Not at hnot
  obtain ⟨v, hv⟩ := hnot
  rw [tsSatisfies_iff] at hv
  push Not at hv
  obtain ⟨hvΓ, hvΔ⟩ := hv
  classical
  obtain ⟨p, hp⟩ := exists_var_notMem_skVars (Γ ∪ Δ)
  rw [Finset.skVars_union, Finset.mem_union, not_or] at hp
  have hcase :=
    (mem_relSum_iff.mp hrel) {.var p} (singleton_mem_singletonInferences (SKFormula.var p))
  rcases hcase with hlp | hk3
  · rw [mem_lpValidSet_iff, lpValid_iff] at hlp
    let v' : α → KleeneThreeChain := fun q ↦ if q = p then .bot else v q
    have hv'Γ : ∀ γ ∈ Γ, γ.eval v' ≠ .bot := by
      intro γ hγ
      have heq : γ.eval v' = γ.eval v := by
        apply SKFormula.eval_eq_of_eqOn_vars
        intro q hq
        have hqp : q ≠ p := fun hqp ↦ hp.1 (hqp ▸ Finset.vars_subset_skVars hγ hq)
        simp [v', hqp]
      rw [heq]
      exact hvΓ γ hγ
    obtain ⟨δ, hδ, hne⟩ := (lpSatisfies_iff v' Γ {.var p}).mp (hlp v') hv'Γ
    rw [Finset.mem_singleton] at hδ
    subst hδ
    simp [v'] at hne
  · rw [mem_k3ValidSet_iff, k3Valid_iff] at hk3
    let v'' : α → KleeneThreeChain := fun q ↦ if q = p then .top else v q
    have hv''p : ∀ φ ∈ ({.var p} : Finset (SKFormula α)), φ.eval v'' = .top := by
      intro φ hφ
      rw [Finset.mem_singleton.mp hφ]
      simp [v'']
    obtain ⟨δ, hδ, htop⟩ := (k3Satisfies_iff v'' {.var p} Δ).mp (hk3 v'') hv''p
    have heq : δ.eval v'' = δ.eval v := by
      apply SKFormula.eval_eq_of_eqOn_vars
      intro q hq
      have hqp : q ≠ p := fun hqp ↦ hp.2 (hqp ▸ Finset.vars_subset_skVars hδ hq)
      simp [v'', hqp]
    rw [heq] at htop
    exact hvΔ δ hδ htop

/-- Over an infinite supply of propositional variables, $\mathbb{TS}^+$ equals the relative sum
of $\mathbb{LP}^+$ and $\mathbb{K}_3^+$ over singleton intermediate formulas. -/
theorem tsValidSet_eq_relSum [Infinite α] :
    tsValidSet α =
      relSum (singletonInferences (SKFormula α)) (lpValidSet α) (k3ValidSet α) :=
  Set.Subset.antisymm tsValidSet_subset_relSum relSum_subset_tsValidSet

/-- When the type of propositional variables `α` is finite, the relative sum of $\mathbb{LP}^+$
and $\mathbb{K}_3^+$ over singleton intermediate formulas is not contained in $\mathbb{TS}^+$. -/
theorem not_relSum_subset_tsValidSet_of_finite [Finite α] :
    ¬ (relSum (singletonInferences (SKFormula α)) (lpValidSet α) (k3ValidSet α) ⊆
      tsValidSet α) := by
  classical
  let ft : Fintype α := Fintype.ofFinite α
  let Γ : Finset (SKFormula α) :=
    (@Finset.univ α ft).image fun p ↦ SKFormula.and (.var p) (.neg (.var p))
  let Δ : Finset (SKFormula α) := {.lambda}
  intro hsub
  have hrel : (Γ, Δ) ∈
      relSum (singletonInferences (SKFormula α)) (lpValidSet α) (k3ValidSet α) := by
    rw [mem_relSum_iff]
    intro Θ hΘ
    obtain ⟨φ, rfl⟩ := mem_singletonInferences_iff.mp hΘ
    by_cases hφ : φ.eval midValuation = .bot
    · right
      rw [mem_k3ValidSet_iff, k3Valid_iff]
      intro v
      rw [k3Satisfies_iff]
      intro hvφ
      have hbot : ∀ w : α → KleeneThreeChain, φ.eval w = .bot := by
        intro w
        by_contra hw
        exact ((eval_mid_ne_bot_and_ne_top φ).1 ⟨w, hw⟩) hφ
      have htop : φ.eval v = .top := hvφ φ (Finset.mem_singleton_self φ)
      rw [hbot v] at htop
      cases htop
    · left
      rw [mem_lpValidSet_iff, lpValid_iff]
      intro v
      rw [lpSatisfies_iff]
      intro hvΓ
      have hvmid : v = midValuation := by
        funext p
        have hpΓ : SKFormula.and (.var p) (.neg (.var p)) ∈ Γ :=
          Finset.mem_image.mpr ⟨p, @Finset.mem_univ α ft p, rfl⟩
        have hne := hvΓ _ hpΓ
        simp only [SKFormula.eval_and, SKFormula.eval_var, SKFormula.eval_neg, ne_eq] at hne
        cases hvp : v p with
        | bot => rw [hvp] at hne; exact absurd rfl hne
        | mid => rfl
        | top => rw [hvp] at hne; exact absurd rfl hne
      rw [hvmid]
      exact ⟨φ, Finset.mem_singleton_self φ, hφ⟩
  have hts : tsValid Γ Δ := (mem_tsValidSet_iff Γ Δ).mp (hsub hrel)
  have hΓmid : ∀ γ ∈ Γ, γ.eval midValuation ≠ .bot := by
    intro γ hγ
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hγ
    simp
  obtain ⟨δ, hδ, htop⟩ :=
    (tsSatisfies_iff midValuation Γ Δ).mp ((tsValid_iff Γ Δ).mp hts midValuation) hΓmid
  rw [Finset.mem_singleton] at hδ
  subst hδ
  simp at htop

/-- The identity `tsValidSet α = relSum (singletonInferences (SKFormula α)) (lpValidSet α)
(k3ValidSet α)` holds if and only if the type of propositional variables `α` is infinite. -/
theorem tsValidSet_eq_relSum_iff_infinite (α : Type*) :
    tsValidSet α =
      relSum (singletonInferences (SKFormula α)) (lpValidSet α) (k3ValidSet α) ↔
    Infinite α := by
  constructor
  · intro heq
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    exact @not_relSum_subset_tsValidSet_of_finite α hnot heq.symm.subset
  · intro hinf
    exact @tsValidSet_eq_relSum α hinf

end RelativeSum

end Papers.arxiv_2401_03436
