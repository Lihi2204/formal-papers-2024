module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Aditi Sethia, "Envy-Free
   and Efficient Allocations for Graphical Valuations", arXiv:2410.14272,
   https://arxiv.org/abs/2410.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14272.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card

/-!
# Unbounded Price of EFX for Ternary Valuations and Lorenz Domination

This module proves **Theorem 10 (`thm:pofinfinity`, `main.tex:414-417`)** of Neeldhara Misra and
Aditi Sethia, *"Envy-Free and Efficient Allocations for Graphical Valuations"* (`arXiv:2410.14272`):
for `{0, 1, d}`-graphical instances, `priceOfEFXUtilTernary = ⊤`, witnessed by the star family
`starTernaryInstance d`. It also provides the discrete Abel summation theorem
`egalitarian_and_nash_max_of_lorenz` lifting Lorenz domination to Egalitarian and Nash optimality.
-/

public section

namespace Papers.arxiv_2410_14272

open Finset
open scoped BigOperators ENNReal

section TernaryPoF

/-- Star graph `K_{1, d}` on `Fin (d + 1)` with center `0` and leaves `1, …, d`. -/
@[expose] def starGraph (d : ℕ) : SimpleGraph (Fin (d + 1)) where
  Adj a b := (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

instance instDecidableRelStarGraph (d : ℕ) : DecidableRel (starGraph d).Adj := fun a b => by
  change Decidable ((a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0))
  infer_instance

/-- The `{0, 1, d}`-graphical star instance on `Fin (d + 1)` from `thm:pofinfinity`: center `0`
values every edge at `d`, while each leaf `k ≥ 1` values its incident edge `s(0, k)` at `1`. -/
@[expose] def starTernaryInstance (d : ℕ) : GraphicalInstance (Fin (d + 1)) ℕ where
  graph := starGraph d
  val i e :=
    if e ∈ (starGraph d).edgeSet ∧ i ∈ e then
      if i = 0 then d else 1
    else 0
  val_nonneg _ _ := Nat.zero_le _
  val_eq_zero_of_notMem i e h := by simp [h]
  val_eq_zero_of_not_edge i e h := by simp [h]

instance instFintypeStarTernaryEdgeSet (d : ℕ) :
    Fintype (starTernaryInstance d).graph.edgeSet := by
  change Fintype (starGraph d).edgeSet
  infer_instance

theorem starTernaryInstance_isTernary (d : ℕ) : (starTernaryInstance d).IsTernary d := by
  rw [GraphicalInstance.isTernary_iff]
  intro i e
  dsimp only [starTernaryInstance]
  split_ifs <;> simp

/-- Every edge of `starGraph d` is `s(0, k)` for a unique nonzero leaf `k`. -/
private theorem starGraph_edge_card (d : ℕ) :
    Fintype.card (starGraph d).edgeSet = d := by
  classical
  let e : Fin d ≃ (starGraph d).edgeSet :=
    { toFun := fun k => ⟨s(0, k.succ), Or.inl ⟨rfl, Fin.succ_ne_zero k⟩⟩
      invFun := fun ed =>
        if h : ∃ k : Fin d, s(0, k.succ) = ed.1 then Classical.choose h else by
          exfalso
          rcases ed with ⟨p, hp⟩
          refine Sym2.ind (fun a b hab hne => ?_) p hp h
          rcases hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · dsimp only at ha hb
            exact hne ⟨b.pred hb, by simp [ha]⟩
          · dsimp only at ha hb
            exact hne ⟨a.pred ha, by simp [hb, Sym2.eq_swap]⟩
      left_inv := fun k => by
        have hex : ∃ k' : Fin d, s(0, k'.succ) = s(0, k.succ) := ⟨k, rfl⟩
        simp only [dite_eq_left hex]
        have hspec := Classical.choose_spec hex
        rw [Sym2.eq_iff] at hspec
        rcases hspec with ⟨_, h⟩ | ⟨h, _⟩
        · exact Fin.succ_injective _ h
        · exact absurd h.symm (Fin.succ_ne_zero _)
      right_inv := fun ed => by
        have hex : ∃ k : Fin d, s(0, k.succ) = ed.1 := by
          rcases ed with ⟨p, hp⟩
          refine Sym2.ind (fun a b hab => ?_) p hp
          rcases hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · dsimp only at ha hb
            exact ⟨b.pred hb, by simp [ha]⟩
          · dsimp only at ha hb
            exact ⟨a.pred ha, by simp [hb, Sym2.eq_swap]⟩
        simp only [dite_eq_left hex]
        exact Subtype.ext (Classical.choose_spec hex) }
  simpa using Fintype.card_congr e.symm

/-- Giving all `d` edges to center `0` achieves utilitarian welfare `d * d`. -/
theorem starTernaryInstance_opt_ge (d : ℕ) :
    ((d * d : ℕ) : ℝ≥0∞) ≤
      optWelfare (starTernaryInstance d)
        (fun φ => ((starTernaryInstance d).utilitarianWelfare φ : ℝ≥0∞)) := by
  let φ_opt : (starTernaryInstance d).Allocation := fun _ => 0
  have hval : (starTernaryInstance d).utilitarianWelfare φ_opt = d * d := by
    rw [GraphicalInstance.utilitarianWelfare_eq_sum_edges]
    have hterm : ∀ e : (starTernaryInstance d).graph.edgeSet,
        (starTernaryInstance d).val 0 e.1 = d := by
      intro ⟨p, hp⟩
      have hp' : p ∈ (starGraph d).edgeSet := hp
      have h0mem : (0 : Fin (d + 1)) ∈ p := by
        refine Sym2.ind (fun a b hab => ?_) p hp'
        rcases hab with ⟨ha, _⟩ | ⟨hb, _⟩
        · dsimp only at ha; rw [ha]; exact Sym2.mem_mk_left _ _
        · dsimp only at hb; rw [hb]; exact Sym2.mem_mk_right _ _
      simp [starTernaryInstance, hp', h0mem]
    simp only [φ_opt, hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact congrArg (· * d) (starGraph_edge_card d)
  rw [← hval]
  exact le_optWelfare (starTernaryInstance d)
    (fun φ => ((starTernaryInstance d).utilitarianWelfare φ : ℝ≥0∞)) φ_opt

/-- In any EFX allocation of `starTernaryInstance d`, center `0` receives at most `1` edge, so
utilitarian welfare is at most `2 * d - 1` (for `1 ≤ d`). -/
theorem starTernaryInstance_efx_le {d : ℕ} (hd : 1 ≤ d) {φ : (starTernaryInstance d).Allocation}
    (hEFX : (starTernaryInstance d).IsEFX φ) :
    (starTernaryInstance d).utilitarianWelfare φ ≤ 2 * d - 1 := by
  classical
  have hcard0 : ((starTernaryInstance d).bundle φ 0).card ≤ 1 := by
    by_contra hgt
    have hge2 : 1 < ((starTernaryInstance d).bundle φ 0).card := Nat.lt_of_not_ge hgt
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.1 hge2
    -- Extract the leaf `i ≠ 0` of `e₁`
    have hleaf : ∃ i : Fin (d + 1), i ≠ 0 ∧ e₁.1 = s(0, i) := by
      rcases e₁ with ⟨p, hp⟩
      refine Sym2.ind (fun a b hab => ?_) p hp
      rcases hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · dsimp only at ha hb; exact ⟨b, hb, by simp [ha]⟩
      · dsimp only at ha hb; exact ⟨a, ha, by simp [hb, Sym2.eq_swap]⟩
    obtain ⟨i, hi0, he₁_eq⟩ := hleaf
    -- Leaf `i` gets utility `0` because its only incident edge `e₁` is owned by `0 ≠ i`!
    have hutil_i : (starTernaryInstance d).agentUtil φ i = 0 := by
      rw [GraphicalInstance.agentUtil_eq, GraphicalInstance.bundleUtil_eq_sum]
      refine Finset.sum_eq_zero fun f hf => ?_
      by_contra hnz
      have hpos := Nat.pos_of_ne_zero hnz
      have hi_in : i ∈ f.1 := (starTernaryInstance d).mem_of_val_pos hpos
      have hf_eq : f = e₁ := by
        apply Subtype.ext
        rw [he₁_eq]
        rcases f with ⟨q, hq⟩
        refine Sym2.ind (fun a b hab hiq => ?_) q hq hi_in
        rcases hab with ⟨ha, _⟩ | ⟨hb, _⟩
        · dsimp only at hiq ha
          rcases Sym2.mem_iff.1 hiq with hia | hib
          · exact absurd (hia.trans ha) hi0
          · simp [ha, hib]
        · dsimp only at hiq hb
          rcases Sym2.mem_iff.1 hiq with hia | hib
          · simp [hb, hia, Sym2.eq_swap]
          · exact absurd (hib.trans hb) hi0
      rw [GraphicalInstance.mem_bundle] at hf he₁
      rw [hf_eq, he₁] at hf
      exact hi0 hf.symm
    -- Yet `e₁ ∈ bundle φ 0 \ {e₂}`, so removing `e₂` leaves utility `1 > 0` for `i`!
    have hEFX_i := ((starTernaryInstance d).isEFX_iff.1 hEFX) i 0 e₂ he₂
    have he₁_sdiff : e₁ ∈ (starTernaryInstance d).bundle φ 0 \ {e₂} :=
      Finset.mem_sdiff.2 ⟨he₁, Finset.notMem_singleton.2 hne⟩
    have hval1 : (starTernaryInstance d).val i e₁.1 = 1 := by
      have him : i ∈ e₁.1 := by rw [he₁_eq]; exact Sym2.mem_mk_right _ _
      have he1m : e₁.1 ∈ (starGraph d).edgeSet := e₁.2
      simp [starTernaryInstance, he1m, him, hi0]
    have hle1 : 1 ≤ (starTernaryInstance d).bundleUtil i
        ((starTernaryInstance d).bundle φ 0 \ {e₂}) := by
      have hle := (starTernaryInstance d).val_le_bundleUtil (i := i) he₁_sdiff
      rwa [hval1] at hle
    omega
  rw [GraphicalInstance.utilitarianWelfare_eq_sum_edges]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (starTernaryInstance d).graph.edgeSet)
    (fun e => φ e = 0) (fun e => (starTernaryInstance d).val (φ e) e.1)
  rw [← hsplit]
  have hbeq : Finset.univ.filter (fun e : (starTernaryInstance d).graph.edgeSet => φ e = 0) =
      (starTernaryInstance d).bundle φ 0 := by
    ext e; simp [GraphicalInstance.mem_bundle]
  have h1 : ∑ e ∈ Finset.univ.filter (fun e => φ e = 0),
      (starTernaryInstance d).val (φ e) e.1 ≤ d * ((starTernaryInstance d).bundle φ 0).card := by
    have hle : ∀ e ∈ Finset.univ.filter (fun e => φ e = 0),
        (starTernaryInstance d).val (φ e) e.1 ≤ d := by
      intro e he
      have h0 : φ e = 0 := (Finset.mem_filter.1 he).2
      rw [h0]
      change (if e.1 ∈ (starGraph d).edgeSet ∧ (0 : Fin (d + 1)) ∈ e.1 then
        if (0 : Fin (d + 1)) = 0 then d else 1 else 0) ≤ d
      split_ifs <;> omega
    calc ∑ e ∈ Finset.univ.filter (fun e => φ e = 0), (starTernaryInstance d).val (φ e) e.1
        ≤ ∑ _ ∈ Finset.univ.filter (fun e => φ e = 0), d := Finset.sum_le_sum hle
      _ = d * ((starTernaryInstance d).bundle φ 0).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm, hbeq]
  have h2 : ∑ e ∈ Finset.univ.filter (fun e => ¬φ e = 0),
      (starTernaryInstance d).val (φ e) e.1 ≤
      (Finset.univ.filter (fun e : (starTernaryInstance d).graph.edgeSet => ¬φ e = 0)).card := by
    have hle : ∀ e ∈ Finset.univ.filter (fun e => ¬φ e = 0),
        (starTernaryInstance d).val (φ e) e.1 ≤ 1 := by
      intro e he
      have hne : φ e ≠ 0 := (Finset.mem_filter.1 he).2
      change (if e.1 ∈ (starGraph d).edgeSet ∧ φ e ∈ e.1 then
        if φ e = 0 then d else 1 else 0) ≤ 1
      split_ifs <;> omega
    calc ∑ e ∈ Finset.univ.filter (fun e => ¬φ e = 0), (starTernaryInstance d).val (φ e) e.1
        ≤ ∑ _ ∈ Finset.univ.filter (fun e => ¬φ e = 0), 1 := Finset.sum_le_sum hle
      _ = _ := by simp
  have hcards : ((starTernaryInstance d).bundle φ 0).card +
      (Finset.univ.filter (fun e : (starTernaryInstance d).graph.edgeSet =>
        ¬φ e = 0)).card = d := by
    have htot := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (starTernaryInstance d).graph.edgeSet))
      (p := fun e => φ e = 0) (f := fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, hbeq] at htot
    exact htot.trans (starGraph_edge_card d)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard0 with hc0 | hc1
  · rw [hc0] at h1 hcards; omega
  · rw [hc1] at h1 hcards; omega

/-- **Theorem 10 (`thm:pofinfinity`, `main.tex:414-417`):** For `{0, 1, d}`-graphical instances,
the Price of EFX with respect to Utilitarian social welfare is unbounded (`⊤` in `ℝ≥0∞`). -/
theorem priceOfEFXUtilTernary_eq_top : priceOfEFXUtilTernary = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt c.toReal
  let d := 2 * M + 1
  have hd : 1 ≤ d := by omega
  have hopt := starTernaryInstance_opt_ge d
  have hfair : optFairWelfare (starTernaryInstance d) (starTernaryInstance d).IsEFX
      (fun φ => ((starTernaryInstance d).utilitarianWelfare φ : ℝ≥0∞)) ≤
      ((2 * d - 1 : ℕ) : ℝ≥0∞) := by
    refine optFairWelfare_le (starTernaryInstance d) fun φ hEFX => ?_
    exact Nat.cast_le.2 (starTernaryInstance_efx_le hd hEFX)
  have hopt_ne0 : optWelfare (starTernaryInstance d)
      (fun φ => ((starTernaryInstance d).utilitarianWelfare φ : ℝ≥0∞)) ≠ 0 := by
    intro h0
    rw [h0] at hopt
    have hpos : (0 : ℝ≥0∞) < ((d * d : ℕ) : ℝ≥0∞) := Nat.cast_pos.2 (Nat.mul_pos hd hd)
    exact not_lt_of_ge hopt hpos
  have hfair_ne_top : optFairWelfare (starTernaryInstance d) (starTernaryInstance d).IsEFX
      (fun φ => ((starTernaryInstance d).utilitarianWelfare φ : ℝ≥0∞)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hfair
  have hM_le_pof : (M : ℝ≥0∞) ≤
      instancePoF (starTernaryInstance d) (starTernaryInstance d).IsEFX
        (fun φ => ((starTernaryInstance d).utilitarianWelfare φ : ℝ≥0∞)) := by
    rw [instancePoF_eq, ENNReal.le_div_iff_mul_le (Or.inr hopt_ne0) (Or.inl hfair_ne_top)]
    -- Actually handle `optFair = 0` directly via cases!
    by_cases hf0 : optFairWelfare (starTernaryInstance d) (starTernaryInstance d).IsEFX
        (fun φ => ((starTernaryInstance d).utilitarianWelfare φ : ℝ≥0∞)) = 0
    · rw [hf0, mul_zero]; exact zero_le
    · calc (M : ℝ≥0∞) * optFairWelfare (starTernaryInstance d) (starTernaryInstance d).IsEFX
              (fun φ => ((starTernaryInstance d).utilitarianWelfare φ : ℝ≥0∞))
          ≤ (M : ℝ≥0∞) * ((2 * d - 1 : ℕ) : ℝ≥0∞) := by gcongr
        _ = ((M * (2 * d - 1) : ℕ) : ℝ≥0∞) := by rw [Nat.cast_mul]
        _ ≤ ((d * d : ℕ) : ℝ≥0∞) := by
            refine Nat.cast_le.2 ?_
            have h1 : 2 * d - 1 = 4 * M + 1 := by omega
            rw [h1]
            dsimp only [d]
            nlinarith
        _ ≤ optWelfare (starTernaryInstance d)
              (fun φ => ((starTernaryInstance d).utilitarianWelfare φ : ℝ≥0∞)) := hopt
  have hlt_M : c < (M : ℝ≥0∞) := by
    have hfin : c ≠ ⊤ := hc.ne
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_natCast M]
    exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.2 (by
      by_contra h0
      have hM0 : M = 0 := by omega
      rw [hM0, Nat.cast_zero] at hM
      linarith [ENNReal.toReal_nonneg (a := c)]))).2 hM
  exact lt_of_lt_of_le hlt_M
    (hM_le_pof.trans (le_priceOfEFXUtilTernary d (d + 1) (starTernaryInstance d)
      (starTernaryInstance_isTernary d)))

end TernaryPoF

/-! ### Lorenz domination and simultaneous Utilitarian / Egalitarian / Nash optimality -/

section LorenzDomination

/-- Discrete Abel summation by parts identity used to lift Lorenz domination to Nash welfare. -/
private theorem sum_range_mul_sub_eq (d g : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range M, d k * (g (k + 1) - g k) =
      d M * g M - d 0 * g 0 + ∑ k ∈ Finset.range M, (d k - d (k + 1)) * g (k + 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- Representation of `Real.log a` (`1 ≤ a ≤ M + 1`) as a concave combination of capped values
`min a (k + 1)`. -/
private theorem log_nat_eq_abel {a M : ℕ} (ha : 1 ≤ a) (haM : a ≤ M + 1) :
    let d : ℕ → ℝ := fun k => Real.log (k + 2 : ℝ) - Real.log (k + 1 : ℝ)
    Real.log (a : ℝ) =
      d M * (a : ℝ) - d 0 +
        ∑ k ∈ Finset.range M, (d k - d (k + 1)) * ((min a (k + 2) : ℕ) : ℝ) := by
  intro d
  let g : ℕ → ℝ := fun k => ((min a (k + 1) : ℕ) : ℝ)
  have hg0 : g 0 = 1 := by
    simp only [g, Nat.zero_add, Nat.min_eq_right ha, Nat.cast_one]
  have hgM : g M = (a : ℝ) := by
    simp only [g, Nat.min_eq_left haM]
  have htele : Real.log (a : ℝ) = ∑ k ∈ Finset.range M, d k * (g (k + 1) - g k) := by
    have hstep : ∀ k ∈ Finset.range M,
        d k * (g (k + 1) - g k) =
          if k < a - 1 then Real.log (k + 2 : ℝ) - Real.log (k + 1 : ℝ) else 0 := by
      intro k _
      simp only [d, g]
      split_ifs with hk
      · have h1 : min a (k + 1 + 1) = k + 2 := Nat.min_eq_right (by omega)
        have h2 : min a (k + 1) = k + 1 := Nat.min_eq_right (by omega)
        rw [h1, h2]
        push_cast
        ring
      · have h1 : min a (k + 1 + 1) = a := Nat.min_eq_left (by omega)
        have h2 : min a (k + 1) = a := Nat.min_eq_left (by omega)
        rw [h1, h2, sub_self, mul_zero]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
    have hfilt : (Finset.range M).filter (fun k => k < a - 1) = Finset.range (a - 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    have ht := Finset.sum_range_sub (fun k : ℕ => Real.log ((k : ℝ) + 1)) (a - 1)
    have harg : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by
      rw [Nat.cast_sub ha]; ring
    have hcongr : ∑ k ∈ Finset.range (a - 1), (Real.log (k + 2 : ℝ) - Real.log (k + 1 : ℝ)) =
        ∑ k ∈ Finset.range (a - 1),
          (Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring_nf
    rw [hcongr, ht, harg]
    simp
  rw [htele, sum_range_mul_sub_eq d g M, hg0, hgM, mul_one]

/-- Concavity of `Real.log`: first differences `log (k + 2) - log (k + 1)` are nonincreasing. -/
private theorem log_diff_antitone (k : ℕ) :
    Real.log (k + 3 : ℝ) - Real.log (k + 2 : ℝ) ≤
      Real.log (k + 2 : ℝ) - Real.log (k + 1 : ℝ) := by
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have h3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  have hle : ((k : ℝ) + 3) * ((k : ℝ) + 1) ≤ ((k : ℝ) + 2) * ((k : ℝ) + 2) := by nlinarith
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_mul h3.ne' h1.ne', Real.log_mul h2.ne' h2.ne'] at hlog
  linarith

/-- If allocation `φ` Lorenz-dominates every allocation `ψ` (in capped sums `∑ min u_v k`), then
`φ` is Egalitarian Maximal and Nash Maximal (and if non-wasteful on a binary instance, Utilitarian
Maximal too). -/
theorem egalitarian_and_nash_max_of_lorenz {V : Type*} [Fintype V] [DecidableEq V]
    {I : GraphicalInstance V ℕ} [Fintype I.graph.edgeSet] {φ : I.Allocation}
    (hlorenz : ∀ ψ : I.Allocation, ∀ k : ℕ,
      ∑ v : V, min (I.agentUtil ψ v) k ≤ ∑ v : V, min (I.agentUtil φ v) k)
    (hum : I.IsUtilitarianMax φ) :
    I.IsEgalitarianMax φ ∧ I.IsNashMax φ := by
  have hegal : I.IsEgalitarianMax φ := by
    rw [I.isEgalitarianMax_iff]
    intro ψ
    rcases isEmpty_or_nonempty V with hempty | hne
    · rw [I.egalitarianWelfare_of_isEmpty, I.egalitarianWelfare_of_isEmpty]
    · rw [I.le_egalitarianWelfare_iff]
      intro v₀
      set k := I.egalitarianWelfare ψ
      have hψ_eq : ∑ v : V, min (I.agentUtil ψ v) k = Fintype.card V * k := by
        have h1 : ∀ v : V, min (I.agentUtil ψ v) k = k := fun v =>
          Nat.min_eq_right (I.egalitarianWelfare_le_agentUtil v)
        simp [h1]
      have hφ_le : ∀ v : V, min (I.agentUtil φ v) k ≤ k := fun v => Nat.min_le_right _ _
      by_contra hlt
      have hlt' : min (I.agentUtil φ v₀) k < k := by
        rw [Nat.min_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hlt))]
        exact Nat.lt_of_not_ge hlt
      have hsum_lt : ∑ v : V, min (I.agentUtil φ v) k < ∑ _ : V, k :=
        Finset.sum_lt_sum (fun v _ => hφ_le v) ⟨v₀, Finset.mem_univ v₀, hlt'⟩
      have hdom := hlorenz ψ k
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_lt
      omega
  refine ⟨hegal, ?_⟩
  rcases isEmpty_or_nonempty V with hempty | hne
  · rw [I.isNashMax_iff]
    intro ψ
    rw [I.nashWelfare_eq, I.nashWelfare_eq, I.nashProduct_eq_prod, I.nashProduct_eq_prod]
    simp
  · rw [I.isNashMax_iff_product]
    intro ψ
    by_cases hzero : ∃ v : V, I.agentUtil ψ v = 0
    · obtain ⟨v, hv⟩ := hzero
      have hprod0 : I.nashProduct ψ = 0 := by
        rw [I.nashProduct_eq_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ v) hv
      rw [hprod0]
      exact Nat.zero_le _
    · push Not at hzero
      have hψ_pos : ∀ v : V, 1 ≤ I.agentUtil ψ v := fun v => Nat.pos_of_ne_zero (hzero v)
      have hegal_pos : 1 ≤ I.egalitarianWelfare ψ := I.le_egalitarianWelfare_iff.2 hψ_pos
      have hφ_pos : ∀ v : V, 1 ≤ I.agentUtil φ v := fun v =>
        hegal_pos.trans (((I.isEgalitarianMax_iff.1 hegal) ψ).trans
          (I.egalitarianWelfare_le_agentUtil v))
      let M := I.utilitarianWelfare φ + I.utilitarianWelfare ψ
      have hψ_le : ∀ v : V, I.agentUtil ψ v ≤ M + 1 := fun v => by
        have h1 : I.agentUtil ψ v ≤ I.utilitarianWelfare ψ := by
          rw [I.utilitarianWelfare_eq_sum]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        omega
      have hφ_le : ∀ v : V, I.agentUtil φ v ≤ M + 1 := fun v => by
        have h1 : I.agentUtil φ v ≤ I.utilitarianWelfare φ := by
          rw [I.utilitarianWelfare_eq_sum]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        omega
      let d : ℕ → ℝ := fun k => Real.log (k + 2 : ℝ) - Real.log (k + 1 : ℝ)
      have hd_nonneg : ∀ k : ℕ, 0 ≤ d k := fun k => by
        have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hle : (k : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
        linarith [Real.log_le_log h1 hle]
      have hd_diff : ∀ k : ℕ, 0 ≤ d k - d (k + 1) := fun k => by
        dsimp only [d]
        have h := log_diff_antitone k
        have h2 : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
        have h1 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
        rw [h2, h1]
        linarith
      have hlog_sum :
          ∑ v : V, Real.log (I.agentUtil ψ v : ℝ) ≤ ∑ v : V, Real.log (I.agentUtil φ v : ℝ) := by
        have hrewrite : ∀ χ : I.Allocation, (∀ v : V, 1 ≤ I.agentUtil χ v) →
            (∀ v : V, I.agentUtil χ v ≤ M + 1) →
            ∑ v : V, Real.log (I.agentUtil χ v : ℝ) =
              d M * (I.utilitarianWelfare χ : ℝ) - (Fintype.card V : ℝ) * d 0 +
                ∑ k ∈ Finset.range M, (d k - d (k + 1)) *
                  ((∑ v : V, min (I.agentUtil χ v) (k + 2) : ℕ) : ℝ) := by
          intro χ hpos hle
          calc ∑ v : V, Real.log (I.agentUtil χ v : ℝ)
              = ∑ v : V, (d M * (I.agentUtil χ v : ℝ) - d 0 +
                  ∑ k ∈ Finset.range M, (d k - d (k + 1)) *
                    ((min (I.agentUtil χ v) (k + 2) : ℕ) : ℝ)) :=
                Finset.sum_congr rfl fun v _ => log_nat_eq_abel (hpos v) (hle v)
            _ = (∑ v : V, d M * (I.agentUtil χ v : ℝ) - ∑ _ : V, d 0) +
                  ∑ v : V, ∑ k ∈ Finset.range M,
                    (d k - d (k + 1)) * ((min (I.agentUtil χ v) (k + 2) : ℕ) : ℝ) := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            _ = d M * (I.utilitarianWelfare χ : ℝ) - (Fintype.card V : ℝ) * d 0 +
                  ∑ k ∈ Finset.range M, (d k - d (k + 1)) *
                    ((∑ v : V, min (I.agentUtil χ v) (k + 2) : ℕ) : ℝ) := by
                rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                  Finset.sum_comm]
                congr 1
                · congr 1
                  rw [I.utilitarianWelfare_eq_sum, Nat.cast_sum]
                · refine Finset.sum_congr rfl fun k _ => ?_
                  rw [← Finset.mul_sum, Nat.cast_sum]
        rw [hrewrite ψ hψ_pos hψ_le, hrewrite φ hφ_pos hφ_le]
        have hum' : (I.utilitarianWelfare ψ : ℝ) ≤ (I.utilitarianWelfare φ : ℝ) :=
          Nat.cast_le.2 ((I.isUtilitarianMax_iff.1 hum) ψ)
        have hterm1 : d M * (I.utilitarianWelfare ψ : ℝ) ≤ d M * (I.utilitarianWelfare φ : ℝ) :=
          mul_le_mul_of_nonneg_left hum' (hd_nonneg M)
        have hterm2 : ∑ k ∈ Finset.range M, (d k - d (k + 1)) *
              ((∑ v : V, min (I.agentUtil ψ v) (k + 2) : ℕ) : ℝ) ≤
            ∑ k ∈ Finset.range M, (d k - d (k + 1)) *
              ((∑ v : V, min (I.agentUtil φ v) (k + 2) : ℕ) : ℝ) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hlorenz ψ (k + 2))) (hd_diff k)
        linarith
      have hexp := Real.exp_le_exp.2 hlog_sum
      rw [Real.exp_sum, Real.exp_sum] at hexp
      have heq_prod : ∀ χ : I.Allocation, (∀ v : V, 1 ≤ I.agentUtil χ v) →
          ∏ v : V, Real.exp (Real.log (I.agentUtil χ v : ℝ)) = (I.nashProduct χ : ℝ) := by
        intro χ hpos
        rw [I.nashProduct_eq_prod, Nat.cast_prod]
        refine Finset.prod_congr rfl fun v _ =>
          Real.exp_log (Nat.cast_pos.2 (hpos v))
      rw [heq_prod ψ hψ_pos, heq_prod φ hφ_pos] at hexp
      exact Nat.cast_le.1 hexp

end LorenzDomination

end Papers.arxiv_2410_14272
