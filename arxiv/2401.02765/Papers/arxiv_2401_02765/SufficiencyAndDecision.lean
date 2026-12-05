module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subramanian Arumugam, Suresh Manjanath
   Hegde, Shashanka Kulamarva, "An improved upper bound for the domination number of a graph",
   arXiv:2401.02765, https://arxiv.org/abs/2401.02765, DOI:
   https://doi.org/10.1007/s12044-025-00850-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.GraphMetric
public import Papers.arxiv_2401_02765.Preliminaries

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Sufficient Conditions, Polynomial-Time Decision, and Open Conjectures

Formalization of the sufficient conditions for $\gamma(G) \le \lfloor\sqrt{n}\rfloor$, the
polynomial-time domination-type decision procedure outside $\mathrm{SCC}(2)$, the two open
conjectures, and concrete witnesses from Subramanian Arumugam, Suresh Manjanath Hegde, and
Shashanka Kulamarva, *An improved upper bound for the domination number of a graph*
(`arXiv:2401.02765`).

## Main declarations

- **Sufficient conditions for $\gamma(G) \le \lfloor\sqrt{n}\rfloor$**:
  `Papers.arxiv_2401_02765.dominationNumber_le_sqrt_of_not_connected_compl_or_three_le_diam`,
  `Papers.arxiv_2401_02765.isDomTypeI_of_not_connected_compl_or_three_le_diam`,
  `Papers.arxiv_2401_02765.isDomTypeII_of_not_connected_or_three_le_diam`,
  `Papers.arxiv_2401_02765.isDomTypeI_of_three_le_ediam_compl`.
- **Polynomial-time domination-type decision outside $\mathrm{SCC}(2)$**:
  `Papers.arxiv_2401_02765.domTypeDeciderBool`,
  `Papers.arxiv_2401_02765.domTypeDeciderBool_def`,
  `Papers.arxiv_2401_02765.computableInPolyTime_domTypeDeciderBool`,
  `Papers.arxiv_2401_02765.domTypeDeciderBool_sound`,
  `Papers.arxiv_2401_02765.exists_polyTime_domTypeDecider`.
- **Open conjectures**: `Papers.arxiv_2401_02765.SccTwoDominationConjecture`,
  `Papers.arxiv_2401_02765.sccTwoDominationConjecture_def`,
  `Papers.arxiv_2401_02765.sccTwoDominationConjecture_iff`,
  `Papers.arxiv_2401_02765.sccTwoDominationConjecture_iff_forall_fintype`,
  `Papers.arxiv_2401_02765.DomTypeDecisionPolyTimeConjecture`,
  `Papers.arxiv_2401_02765.domTypeDecisionPolyTimeConjecture_def`,
  `Papers.arxiv_2401_02765.domTypeDecisionPolyTimeConjecture_iff`.
- **Concrete witnesses**: `Papers.arxiv_2401_02765.cycleGraphFive_sccTwo_ceil_sqrt`,
  `Papers.arxiv_2401_02765.pathGraphFour_not_isCompSelfCentered_two`,
  `Papers.arxiv_2401_02765.domTypeDeciderBool_pathGraph_four`,
  `Papers.arxiv_2401_02765.domTypeDeciderBool_pathGraph_five`,
  `Papers.arxiv_2401_02765.domTypeDeciderBool_top_fin_four`,
  `Papers.arxiv_2401_02765.domTypeDeciderBool_bot_fin_four`.

## Source correspondence

Corresponds to `Domination.tex` (`arXiv:2401.02765`):
- `\label{thm:SuffiCondnDom}` (`Domination.tex:281-294`):
  `Papers.arxiv_2401_02765.dominationNumber_le_sqrt_of_not_connected_compl_or_three_le_diam`,
  `Papers.arxiv_2401_02765.isDomTypeI_of_not_connected_compl_or_three_le_diam`,
  `Papers.arxiv_2401_02765.isDomTypeII_of_not_connected_or_three_le_diam`,
  `Papers.arxiv_2401_02765.isDomTypeI_of_three_le_ediam_compl`.
- `\label{thm:DomTypeDecision}` (`Domination.tex:313-325`):
  `Papers.arxiv_2401_02765.domTypeDeciderBool`,
  `Papers.arxiv_2401_02765.computableInPolyTime_domTypeDeciderBool`,
  `Papers.arxiv_2401_02765.domTypeDeciderBool_sound`,
  `Papers.arxiv_2401_02765.exists_polyTime_domTypeDecider`.
- Open conjectures (`Domination.tex:40, 329-331`):
  `Papers.arxiv_2401_02765.SccTwoDominationConjecture`,
  `Papers.arxiv_2401_02765.DomTypeDecisionPolyTimeConjecture`.
- Concrete witnesses (`Domination.tex:333`, `pathGraph 4`, `pathGraph 5`, `⊤`, `⊥`):
  `Papers.arxiv_2401_02765.cycleGraphFive_sccTwo_ceil_sqrt`,
  `Papers.arxiv_2401_02765.pathGraphFour_not_isCompSelfCentered_two`,
  `Papers.arxiv_2401_02765.domTypeDeciderBool_pathGraph_four`,
  `Papers.arxiv_2401_02765.domTypeDeciderBool_pathGraph_five`,
  `Papers.arxiv_2401_02765.domTypeDeciderBool_top_fin_four`,
  `Papers.arxiv_2401_02765.domTypeDeciderBool_bot_fin_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_02765

open SimpleGraph

/-! ### 1. Sufficient Conditions for $\gamma(G) \le \lfloor\sqrt{n}\rfloor$ -/

section SufficientConditions

variable {V : Type*}

private lemma isDomTypeI_of_isUniversal [Fintype V] {G : SimpleGraph V}
    (hn : 1 ≤ Fintype.card V) {v : V} (hv : G.IsUniversal v) : IsDomTypeI G := by
  classical
  rw [isDomTypeI_iff]
  have hdom : G.IsDominatingSet (({v} : Finset V) : Set V) := fun w hw ↦
    ⟨v, by simp, (hv (fun h ↦ hw (by simp [h]))).symm⟩
  have hle : G.dominationNumber ≤ 1 :=
    (G.dominationNumber_le_of_isDominatingSet hdom).trans_eq (Finset.card_singleton v)
  exact hle.trans (Nat.le_sqrt.mpr (by omega))

private lemma exists_isIsolated_of_not_connected_of_card_le_three [Fintype V]
    {H : SimpleGraph V} (hn : 2 ≤ Fintype.card V) (hle : Fintype.card V ≤ 3)
    (hnc : ¬ H.Connected) : ∃ v : V, H.IsIsolated v := by
  classical
  by_contra hno
  push Not at hno
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hnot_pre : ¬ H.Preconnected := fun hp ↦ hnc ⟨hp⟩
  rw [Preconnected] at hnot_pre
  push Not at hnot_pre
  obtain ⟨a, b, hnab⟩ := hnot_pre
  have hdeg : ∀ v : V, ∃ w : V, H.Adj v w := fun v ↦ by
    by_contra hiso
    push Not at hiso
    exact hno v hiso
  obtain ⟨a', ha'⟩ := hdeg a
  obtain ⟨b', hb'⟩ := hdeg b
  have hab : a ≠ b := fun h ↦ hnab (h ▸ Reachable.refl a)
  have haa' : a ≠ a' := H.ne_of_adj ha'
  have hbb' : b ≠ b' := H.ne_of_adj hb'
  have ha'b : a' ≠ b := fun h ↦ hnab (h ▸ ha'.reachable)
  have hab' : a ≠ b' := fun h ↦ hnab (h ▸ hb'.symm.reachable)
  have ha'b' : a' ≠ b' := fun h ↦ hnab (ha'.reachable.trans (h ▸ hb'.symm.reachable))
  have hcard : ({a, a', b, b'} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbb']
    · simp [ha'b, ha'b']
    · simp [haa', hab, hab']
  have hle4 : 4 ≤ Fintype.card V := hcard ▸ Finset.card_le_univ _
  omega

private lemma diam_lt_card_of_connected [Fintype V] {H : SimpleGraph V} (hconn : H.Connected) :
    H.diam < Fintype.card V := by
  have hne : Nonempty V := hconn.nonempty
  obtain ⟨u, v, huv⟩ := H.exists_dist_eq_diam
  obtain ⟨p, hp, hlen⟩ := (hconn u v).exists_path_of_dist
  rw [← huv, ← hlen]
  exact hp.length_lt

/-- If a finite graph `G` of order at least `2` has disconnected complement `Gᶜ` or
$3 \le \mathrm{diam}(\overline{G})$, then $\gamma(G) \le \lfloor\sqrt{|V(G)|}\rfloor$. -/
theorem dominationNumber_le_sqrt_of_not_connected_compl_or_three_le_diam [Fintype V]
    {G : SimpleGraph V} (hn : 2 ≤ Fintype.card V) (hcond : ¬ Gᶜ.Connected ∨ 3 ≤ Gᶜ.diam) :
    G.dominationNumber ≤ Nat.sqrt (Fintype.card V) := by
  have hnot3 : ¬ 3 ≤ (Gᶜ)ᶜ.dominationNumber := by
    intro hdom3
    rcases hcond with hnc | hdiam
    · exact hnc (connected_of_three_le_compl_dominationNumber hdom3)
    · have hle2 := diam_le_two_of_three_le_compl_dominationNumber (G := Gᶜ) hdom3
      omega
  rw [compl_compl] at hnot3
  have hle2 : G.dominationNumber ≤ 2 := by omega
  by_cases h4 : 4 ≤ Fintype.card V
  · exact hle2.trans (Nat.le_sqrt.mpr (by omega))
  · have hle3 : Fintype.card V ≤ 3 := by omega
    have hnc : ¬ Gᶜ.Connected := by
      rcases hcond with hnc | hdiam
      · exact hnc
      · have hed_ne : Gᶜ.ediam ≠ ⊤ := ediam_ne_top_of_diam_ne_zero (by omega)
        have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        have hconn : Gᶜ.Connected := Gᶜ.connected_of_ediam_ne_top hed_ne
        have hlt := diam_lt_card_of_connected hconn
        omega
    obtain ⟨v, hv⟩ := exists_isIsolated_of_not_connected_of_card_le_three hn hle3 hnc
    exact (isDomTypeI_of_isUniversal (by omega) (G.isIsolated_compl_iff_isUniversal.mp hv))

/-- If `G` has order at least `2` and `Gᶜ` is disconnected or `3 ≤ Gᶜ.diam`, then `G` is in
domination type-I. -/
theorem isDomTypeI_of_not_connected_compl_or_three_le_diam [Fintype V] {G : SimpleGraph V}
    (hn : 2 ≤ Fintype.card V) (hcond : ¬ Gᶜ.Connected ∨ 3 ≤ Gᶜ.diam) : IsDomTypeI G := by
  rw [isDomTypeI_iff]
  exact dominationNumber_le_sqrt_of_not_connected_compl_or_three_le_diam hn hcond

/-- If `G` has order at least `2` and `G` is disconnected or `3 ≤ G.diam`, then `G` is in
domination type-II. -/
theorem isDomTypeII_of_not_connected_or_three_le_diam [Fintype V] {G : SimpleGraph V}
    (hn : 2 ≤ Fintype.card V) (hcond : ¬ G.Connected ∨ 3 ≤ G.diam) : IsDomTypeII G := by
  rw [isDomTypeII_iff_compl]
  refine isDomTypeI_of_not_connected_compl_or_three_le_diam hn ?_
  simpa [compl_compl] using hcond

/-- If `G` has order at least `2` and extended complement diameter
$3 \le \mathrm{ediam}(\overline{G})$ (covering both disconnected complements with
$\mathrm{ediam}(\overline{G}) = \top$ and finite diameter at least `3`), then `G` is in
domination type-I. -/
theorem isDomTypeI_of_three_le_ediam_compl [Fintype V] {G : SimpleGraph V}
    (hn : 2 ≤ Fintype.card V) (hed : 3 ≤ Gᶜ.ediam) : IsDomTypeI G := by
  refine isDomTypeI_of_not_connected_compl_or_three_le_diam hn ?_
  by_cases hconn : Gᶜ.Connected
  · refine Or.inr ?_
    have hed_ne : Gᶜ.ediam ≠ ⊤ :=
      have := hconn.nonempty; Gᶜ.connected_iff_ediam_ne_top.mp hconn
    rw [← Gᶜ.natCast_diam_eq_ediam_iff.mpr hed_ne,
      show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, Nat.cast_le] at hed
    exact hed
  · exact Or.inl hconn

end SufficientConditions

/-! ### 2. Polynomial-Time Domination-Type Decision Outside $\mathrm{SCC}(2)$ -/

section DecisionProcedure

/-- Polynomial-time Boolean decider for domination type-I vs. type-II outside $\mathrm{SCC}(2)$:
returns `true` if `I.2ᶜ` is disconnected, or if `I.2` is connected and
$3 \le \mathrm{diam}(\overline{G})$, $\mathrm{diam}(G) = 1$, or
$\mathrm{rad}(G).\mathrm{toNat} = 1$; otherwise returns `false`. -/
noncomputable def domTypeDeciderBool (I : FinGraph) : Bool :=
  !(Computability.finGraphIsConnectedBool ⟨I.1, I.2ᶜ⟩) ||
    (Computability.finGraphIsConnectedBool I &&
      (decide (3 ≤ (⟨I.1, I.2ᶜ⟩ : FinGraph).2.diam) ||
        decide (I.2.diam = 1) || decide (I.2.radius.toNat = 1)))

/-- Definitional unfolding of `Papers.arxiv_2401_02765.domTypeDeciderBool`. -/
lemma domTypeDeciderBool_def (I : FinGraph) :
    domTypeDeciderBool I =
      (!(Computability.finGraphIsConnectedBool ⟨I.1, I.2ᶜ⟩) ||
        (Computability.finGraphIsConnectedBool I &&
          (decide (3 ≤ (⟨I.1, I.2ᶜ⟩ : FinGraph).2.diam) ||
            decide (I.2.diam = 1) || decide (I.2.radius.toNat = 1)))) :=
  rfl

/-- `Papers.arxiv_2401_02765.domTypeDeciderBool` is computable in deterministic polynomial time
under `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_domTypeDeciderBool :
    Computability.ComputableInPolyTime encodeFinGraph Computability.encodeBool
      domTypeDeciderBool := by
  have hcConn :
      Computability.ComputableInPolyTime encodeFinGraph Computability.encodeBool
        (fun I ↦ !(Computability.finGraphIsConnectedBool ⟨I.1, I.2ᶜ⟩)) :=
    (Computability.computableInPolyTime_compl_finGraph.comp
      Computability.computableInPolyTime_isConnected_finGraph).not
  have hcDiam :
      Computability.ComputableInPolyTime encodeFinGraph Computability.encodeBool
        (fun I ↦ decide (3 ≤ (⟨I.1, I.2ᶜ⟩ : FinGraph).2.diam)) :=
    ((Computability.computableInPolyTime_const encodeFinGraph Computability.unaryUnit 3).prodMk
      (Computability.computableInPolyTime_compl_finGraph.comp
        Computability.computableInPolyTime_diam_finGraph)).comp
      Computability.computableInPolyTime_le_unary
  have hd1 :
      Computability.ComputableInPolyTime encodeFinGraph Computability.encodeBool
        (fun I ↦ decide (I.2.diam = 1)) :=
    (Computability.computableInPolyTime_diam_finGraph.prodMk
      (Computability.computableInPolyTime_const encodeFinGraph Computability.unaryUnit 1)).comp
      Computability.computableInPolyTime_eq_unary
  have hr1 :
      Computability.ComputableInPolyTime encodeFinGraph Computability.encodeBool
        (fun I ↦ decide (I.2.radius.toNat = 1)) :=
    (Computability.computableInPolyTime_radius_finGraph.prodMk
      (Computability.computableInPolyTime_const encodeFinGraph Computability.unaryUnit 1)).comp
      Computability.computableInPolyTime_eq_unary
  exact (hcConn.or (Computability.computableInPolyTime_isConnected_finGraph.and
    ((hcDiam.or hd1).or hr1))).of_eq fun _ ↦ rfl

private lemma isDomTypeI_of_diam_or_radius_eq_one {I : FinGraph} (hI : 2 ≤ I.1)
    (hconn : I.2.Connected) (h : I.2.diam = 1 ∨ I.2.radius.toNat = 1) : IsDomTypeI I.2 := by
  have hrad1 : I.2.radius = 1 := by
    rcases h with hd | hr
    · have hed_ne : I.2.ediam ≠ ⊤ :=
        have := hconn.nonempty; I.2.connected_iff_ediam_ne_top.mp hconn
      have hed1 : I.2.ediam = 1 := by
        rw [← I.2.natCast_diam_eq_ediam_iff.mpr hed_ne, hd, Nat.cast_one]
      exact Computability.radius_eq_one_of_ediam_eq_one I hed1
    · have hr_ne : I.2.radius ≠ ⊤ := have := hconn.nonempty; I.2.radius_ne_top_iff.mpr hconn
      rw [← ENat.natCast_toNat hr_ne, hr, Nat.cast_one]
  obtain ⟨u, hu⟩ := (Computability.hasUniversal_iff_radius_eq_one hI).mp hrad1
  exact isDomTypeI_of_isUniversal (by simp; omega) hu

/-- Soundness of `Papers.arxiv_2401_02765.domTypeDeciderBool` outside $\mathrm{SCC}(2)$: for
every `I : SimpleGraph.FinGraph` with `¬ I.2.IsCompSelfCentered 2`, returning `true` implies
`Papers.arxiv_2401_02765.IsDomTypeI I.2` and returning `false` implies
`Papers.arxiv_2401_02765.IsDomTypeII I.2`. -/
theorem domTypeDeciderBool_sound {I : FinGraph} (hnot : ¬ I.2.IsCompSelfCentered 2) :
    (domTypeDeciderBool I = true → IsDomTypeI I.2) ∧
      (domTypeDeciderBool I = false → IsDomTypeII I.2) := by
  rcases I with ⟨n, G⟩
  dsimp only
  by_cases hn0 : n = 0
  · subst hn0
    have hnc : ¬ Gᶜ.Connected := fun hc ↦ by
      obtain ⟨w⟩ := hc.nonempty; exact Fin.elim0 w
    have hc_false : Computability.finGraphIsConnectedBool ⟨0, Gᶜ⟩ = false :=
      Bool.eq_false_iff.mpr fun h ↦
        hnc ((Computability.finGraphIsConnectedBool_eq_true_iff ⟨0, Gᶜ⟩).mp h)
    have hdec : domTypeDeciderBool ⟨0, G⟩ = true := by
      rw [domTypeDeciderBool_def, hc_false]; rfl
    refine ⟨fun _ ↦ ?_, fun hf ↦ absurd (hdec.symm.trans hf) (by decide)⟩
    rw [isDomTypeI_iff, dominationNumber_of_isEmpty]; simp
  · by_cases hn1 : n = 1
    · subst hn1
      have : Nonempty (Fin 1) := ⟨0⟩
      have hc : Gᶜ.Connected := ⟨fun a b ↦ by
        obtain rfl := Subsingleton.elim a b; exact Reachable.refl a⟩
      have hg : G.Connected := ⟨fun a b ↦ by
        obtain rfl := Subsingleton.elim a b; exact Reachable.refl a⟩
      have hc_true : Computability.finGraphIsConnectedBool ⟨1, Gᶜ⟩ = true :=
        (Computability.finGraphIsConnectedBool_eq_true_iff ⟨1, Gᶜ⟩).mpr hc
      have hg_true : Computability.finGraphIsConnectedBool ⟨1, G⟩ = true :=
        (Computability.finGraphIsConnectedBool_eq_true_iff ⟨1, G⟩).mpr hg
      have hcd : (⟨1, Gᶜ⟩ : FinGraph).2.diam = 0 := diam_eq_zero.mpr (Or.inr inferInstance)
      have hgd : G.diam = 0 := diam_eq_zero.mpr (Or.inr inferInstance)
      have hgr : G.radius.toNat = 0 := by
        have hrz : G.radius = 0 := radius_eq_zero_iff.mpr ⟨⟨0⟩, inferInstance⟩
        simp [hrz]
      have hdec : domTypeDeciderBool ⟨1, G⟩ = false := by
        rw [domTypeDeciderBool_def, hc_true, hg_true, hcd, hgd, hgr]; decide
      refine ⟨fun ht ↦ absurd (hdec.symm.trans ht) (by decide), fun _ ↦ ?_⟩
      have hsq1 : Nat.sqrt (Fintype.card (Fin 1)) = 1 := by simp
      rw [isDomTypeII_iff, hsq1]
      exact Gᶜ.dominationNumber_le_card.trans_eq (Fintype.card_fin 1)
    · have h2 : 2 ≤ n := by omega
      have hcard2 : 2 ≤ Fintype.card (Fin n) := by simp [h2]
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h2
      constructor
      · intro ht
        rw [domTypeDeciderBool_def] at ht
        simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          Computability.finGraphIsConnectedBool_eq_true_iff, Bool.and_eq_true,
          decide_eq_true_eq] at ht
        rcases ht with hnc | ⟨hconn, ((hcd | hgd) | hgr)⟩
        · exact isDomTypeI_of_not_connected_compl_or_three_le_diam hcard2 (Or.inl hnc)
        · exact isDomTypeI_of_not_connected_compl_or_three_le_diam hcard2 (Or.inr hcd)
        · exact isDomTypeI_of_diam_or_radius_eq_one h2 hconn (Or.inl hgd)
        · exact isDomTypeI_of_diam_or_radius_eq_one h2 hconn (Or.inr hgr)
      · intro hf
        rw [domTypeDeciderBool_def] at hf
        dsimp only at hf
        by_cases hc_conn : Gᶜ.Connected
        · have hc_true : Computability.finGraphIsConnectedBool ⟨n, Gᶜ⟩ = true :=
            (Computability.finGraphIsConnectedBool_eq_true_iff ⟨n, Gᶜ⟩).mpr hc_conn
          rw [hc_true, Bool.not_true, Bool.false_or] at hf
          by_cases hconn : G.Connected
          · have hg_true : Computability.finGraphIsConnectedBool ⟨n, G⟩ = true :=
              (Computability.finGraphIsConnectedBool_eq_true_iff ⟨n, G⟩).mpr hconn
            rw [hg_true, Bool.true_and] at hf
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hf
            rcases hf with ⟨⟨hcd_lt, hgd_ne1⟩, hgr_ne1⟩
            have hcd_le2 : Gᶜ.diam ≤ 2 := by omega
            by_cases hgd3 : 3 ≤ G.diam
            · exact isDomTypeII_of_not_connected_or_three_le_diam hcard2 (Or.inr hgd3)
            · have hed_ne : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
              have hgd_ne0 : G.diam ≠ 0 := diam_ne_zero_of_ediam_ne_top hed_ne
              have hgd2 : G.diam = 2 := by omega
              have hrad_ne_top : G.radius ≠ ⊤ := G.radius_ne_top_iff.mpr hconn
              have hrad_ne0 : G.radius ≠ 0 := G.radius_ne_zero_of_nontrivial
              have hgr_ne0 : G.radius.toNat ≠ 0 := by
                intro hz
                apply hrad_ne0
                rw [← ENat.natCast_toNat hrad_ne_top, hz, Nat.cast_zero]
              have hgr_le : G.radius.toNat ≤ G.diam :=
                ENat.toNat_le_toNat G.radius_le_ediam hed_ne
              have hgr2 : G.radius.toNat = 2 := by omega
              have hced_ne : Gᶜ.ediam ≠ ⊤ := Gᶜ.connected_iff_ediam_ne_top.mp hc_conn
              have hcd_ne0 : Gᶜ.diam ≠ 0 := diam_ne_zero_of_ediam_ne_top hced_ne
              rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hcd_ne0) with hcd1 | hcd_gt1
              · rw [isDomTypeII_iff_compl]
                exact isDomTypeI_of_diam_or_radius_eq_one (I := ⟨n, Gᶜ⟩) h2 hc_conn
                  (Or.inl hcd1.symm)
              · have hcd2 : Gᶜ.diam = 2 := by omega
                have hcrad_ne_top : Gᶜ.radius ≠ ⊤ := Gᶜ.radius_ne_top_iff.mpr hc_conn
                have hcrad_ne0 : Gᶜ.radius ≠ 0 := Gᶜ.radius_ne_zero_of_nontrivial
                have hcr_ne0 : Gᶜ.radius.toNat ≠ 0 := by
                  intro hz
                  apply hcrad_ne0
                  rw [← ENat.natCast_toNat hcrad_ne_top, hz, Nat.cast_zero]
                have hcr_le : Gᶜ.radius.toNat ≤ Gᶜ.diam :=
                  ENat.toNat_le_toNat Gᶜ.radius_le_ediam hced_ne
                rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hcr_ne0) with hcr1 | hcr_gt1
                · rw [isDomTypeII_iff_compl]
                  exact isDomTypeI_of_diam_or_radius_eq_one (I := ⟨n, Gᶜ⟩) h2 hc_conn
                    (Or.inr hcr1.symm)
                · have hcr2 : Gᶜ.radius.toNat = 2 := by omega
                  exfalso
                  apply hnot
                  exact (isCompSelfCentered_iff_connected_toNat (by decide : 1 ≤ 2)).mpr
                    ⟨hconn, hc_conn, hgr2, hgd2, hcr2, hcd2⟩
          · exact isDomTypeII_of_not_connected_or_three_le_diam hcard2 (Or.inl hconn)
        · have hc_false : Computability.finGraphIsConnectedBool ⟨n, Gᶜ⟩ = false :=
            Bool.eq_false_iff.mpr fun h ↦
              hc_conn ((Computability.finGraphIsConnectedBool_eq_true_iff ⟨n, Gᶜ⟩).mp h)
          rw [hc_false, Bool.not_false, Bool.true_or] at hf
          exact absurd hf (by decide)

/-- For graphs outside $\mathrm{SCC}(2)$, deciding domination type-I vs. type-II is computable in
deterministic polynomial time. -/
theorem exists_polyTime_domTypeDecider :
    ∃ d : FinGraph → Bool,
      Computability.ComputableInPolyTime encodeFinGraph Computability.encodeBool d ∧
        ∀ I : FinGraph, ¬ I.2.IsCompSelfCentered 2 →
          (d I = true → IsDomTypeI I.2) ∧ (d I = false → IsDomTypeII I.2) :=
  ⟨domTypeDeciderBool, computableInPolyTime_domTypeDeciderBool,
    fun _ hnot ↦ domTypeDeciderBool_sound hnot⟩

end DecisionProcedure

/-! ### 3. Open Conjectures -/

section OpenConjectures

universe u

/-- Open conjecture on $2$-complementary self-centered graphs: every $G \in \mathrm{SCC}(2)$ of
order `n` satisfies $\gamma(G) \le \lceil\sqrt{n}\rceil$ and
$\gamma(\overline{G}) \le \lceil\sqrt{n}\rceil$. -/
def SccTwoDominationConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsCompSelfCentered 2 →
    G.dominationNumber ≤ Nat.ceil (Real.sqrt n) ∧
      Gᶜ.dominationNumber ≤ Nat.ceil (Real.sqrt n)

/-- Definitional unfolding of `Papers.arxiv_2401_02765.SccTwoDominationConjecture`. -/
lemma sccTwoDominationConjecture_def :
    SccTwoDominationConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsCompSelfCentered 2 →
        G.dominationNumber ≤ Nat.ceil (Real.sqrt n) ∧
          Gᶜ.dominationNumber ≤ Nat.ceil (Real.sqrt n)) :=
  rfl

@[simp, grind =]
lemma sccTwoDominationConjecture_iff :
    SccTwoDominationConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsCompSelfCentered 2 →
        G.dominationNumber ≤ Nat.ceil (Real.sqrt n) ∧
          Gᶜ.dominationNumber ≤ Nat.ceil (Real.sqrt n) :=
  Iff.rfl

/-- Universe-polymorphic equivalence between
`Papers.arxiv_2401_02765.SccTwoDominationConjecture` on `Fin n` and quantification over all
finite types `V : Type u`. -/
theorem sccTwoDominationConjecture_iff_forall_fintype :
    SccTwoDominationConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), G.IsCompSelfCentered 2 →
        G.dominationNumber ≤ Nat.ceil (Real.sqrt (Fintype.card V)) ∧
          Gᶜ.dominationNumber ≤ Nat.ceil (Real.sqrt (Fintype.card V)) := by
  refine ⟨fun h V _ G hG ↦ ?_, fun h n G hG ↦ ?_⟩
  · classical
    let e := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
    let iso : G ≃g G' := Iso.map e G
    have hG' : G'.IsCompSelfCentered 2 := hG.congr iso
    obtain ⟨h1, h2⟩ := h (Fintype.card V) G' hG'
    rw [iso.dominationNumber_eq, iso.compl.dominationNumber_eq]
    exact ⟨h1, h2⟩
  · let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let G' : SimpleGraph (ULift.{u} (Fin n)) := G.map e.toEmbedding
    let iso : G ≃g G' := Iso.map e G
    have hG' : G'.IsCompSelfCentered 2 := hG.congr iso
    obtain ⟨h1, h2⟩ := h G' hG'
    rw [Fintype.card_ulift, Fintype.card_fin] at h1 h2
    rw [iso.dominationNumber_eq, iso.compl.dominationNumber_eq]
    exact ⟨h1, h2⟩

/-- Open complexity conjecture: deciding for an arbitrary finite graph `G` whether `G` is in
domination type-I or domination type-II can be solved in deterministic polynomial time. -/
def DomTypeDecisionPolyTimeConjecture : Prop :=
  ∃ d : FinGraph → Bool,
    Computability.ComputableInPolyTime encodeFinGraph Computability.encodeBool d ∧
      ∀ I : FinGraph, (d I = true → IsDomTypeI I.2) ∧ (d I = false → IsDomTypeII I.2)

/-- Definitional unfolding of
`Papers.arxiv_2401_02765.DomTypeDecisionPolyTimeConjecture`. -/
lemma domTypeDecisionPolyTimeConjecture_def :
    DomTypeDecisionPolyTimeConjecture =
      (∃ d : FinGraph → Bool,
        Computability.ComputableInPolyTime encodeFinGraph Computability.encodeBool d ∧
          ∀ I : FinGraph, (d I = true → IsDomTypeI I.2) ∧ (d I = false → IsDomTypeII I.2)) :=
  rfl

@[simp, grind =]
lemma domTypeDecisionPolyTimeConjecture_iff :
    DomTypeDecisionPolyTimeConjecture ↔
      ∃ d : FinGraph → Bool,
        Computability.ComputableInPolyTime encodeFinGraph Computability.encodeBool d ∧
          ∀ I : FinGraph, (d I = true → IsDomTypeI I.2) ∧ (d I = false → IsDomTypeII I.2) :=
  Iff.rfl

end OpenConjectures

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Concrete witness for `Papers.arxiv_2401_02765.SccTwoDominationConjecture`:
$C_5 \in \mathrm{SCC}(2)$ and both $\gamma(C_5) \le \lceil\sqrt{5}\rceil$ and
$\gamma(\overline{C_5}) \le \lceil\sqrt{5}\rceil$. -/
theorem cycleGraphFive_sccTwo_ceil_sqrt :
    (cycleGraph 5).IsCompSelfCentered 2 ∧
      (cycleGraph 5).dominationNumber ≤ Nat.ceil (Real.sqrt (Fintype.card (Fin 5))) ∧
      (cycleGraph 5)ᶜ.dominationNumber ≤ Nat.ceil (Real.sqrt (Fintype.card (Fin 5))) := by
  have hlt1 : 1 < Nat.ceil (Real.sqrt (Fintype.card (Fin 5))) := by
    rw [Fintype.card_fin, Nat.lt_ceil]
    simpa using Real.lt_sqrt_of_sq_lt (by norm_num)
  have hceil : 2 ≤ Nat.ceil (Real.sqrt (Fintype.card (Fin 5))) := by omega
  have hsq5 : Nat.sqrt (Fintype.card (Fin 5)) = 2 := by
    rw [Fintype.card_fin]; exact Nat.sqrt_add_eq 2 (a := 1) (by decide)
  have hI := isDomTypeI_cycleGraph_five
  have hII := isDomTypeII_cycleGraph_five
  rw [isDomTypeI_iff, hsq5] at hI
  rw [isDomTypeII_iff, hsq5] at hII
  exact ⟨isCompSelfCentered_cycleGraph_five, hI.trans hceil, hII.trans hceil⟩

/-- Witness outside $\mathrm{SCC}(2)$: `pathGraph 4` is not $2$-complementary self-centered
since its extended diameter is `3 ≠ 2`. -/
theorem pathGraphFour_not_isCompSelfCentered_two : ¬ (pathGraph 4).IsCompSelfCentered 2 := by
  rw [isCompSelfCentered_iff]
  rintro ⟨_, hed, _⟩
  rw [Computability.pathGraphFour_ediam_eq_three] at hed
  exact absurd hed (by decide)

private def p4ComplIso : pathGraph 4 ≃g (pathGraph 4)ᶜ where
  toFun := ![2, 0, 3, 1]
  invFun := ![1, 3, 0, 2]
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> decide

/-- Concrete decision witness on `pathGraph 4`: since `(pathGraph 4)ᶜ ≃g pathGraph 4` has
diameter `3`, `domTypeDeciderBool ⟨4, pathGraph 4⟩ = true`, and `pathGraph 4` belongs to both
domination type-I and domination type-II. -/
theorem domTypeDeciderBool_pathGraph_four :
    domTypeDeciderBool ⟨4, pathGraph 4⟩ = true ∧
      IsDomTypeI (pathGraph 4) ∧ IsDomTypeII (pathGraph 4) := by
  have hc_conn : (pathGraph 4)ᶜ.Connected :=
    p4ComplIso.connected_iff.mp Computability.pathGraphFour_mem_connected
  have hced : (pathGraph 4)ᶜ.ediam = 3 :=
    p4ComplIso.ediam_eq.trans Computability.pathGraphFour_ediam_eq_three
  have hcd : (pathGraph 4)ᶜ.diam = 3 := by simp [SimpleGraph.diam, hced]
  have hdec : domTypeDeciderBool ⟨4, pathGraph 4⟩ = true := by
    rw [domTypeDeciderBool_def]
    have h1 := (Computability.finGraphIsConnectedBool_eq_true_iff ⟨4, pathGraph 4⟩).mpr
      Computability.pathGraphFour_mem_connected
    have h2 := (Computability.finGraphIsConnectedBool_eq_true_iff ⟨4, (pathGraph 4)ᶜ⟩).mpr
      hc_conn
    simp [h1, h2, hcd]
  have hI : IsDomTypeI (pathGraph 4) :=
    (domTypeDeciderBool_sound pathGraphFour_not_isCompSelfCentered_two).1 hdec
  have hgd : (pathGraph 4).diam = 3 := by
    simp [SimpleGraph.diam, Computability.pathGraphFour_ediam_eq_three]
  have hII : IsDomTypeII (pathGraph 4) :=
    isDomTypeII_of_not_connected_or_three_le_diam (by decide) (Or.inr (by omega))
  exact ⟨hdec, hI, hII⟩

/-- Concrete connected `false`-output witness: `pathGraph 5` lies outside $\mathrm{SCC}(2)$,
`domTypeDeciderBool ⟨5, pathGraph 5⟩ = false`, and `pathGraph 5` is in domination type-II. -/
theorem domTypeDeciderBool_pathGraph_five :
    ¬ (pathGraph 5).IsCompSelfCentered 2 ∧
      domTypeDeciderBool ⟨5, pathGraph 5⟩ = false ∧ IsDomTypeII (pathGraph 5) := by
  have hconn : (pathGraph 5).Connected := connected_pathGraph_add_one 4
  have hed : (pathGraph 5).ediam = 4 := by
    refine le_antisymm (iSup_le fun u ↦ ?_) ?_
    · rw [eccent_pathGraph]; fin_cases u <;> decide
    · calc (4 : ℕ∞) = (pathGraph 5).eccent 0 := by rw [eccent_pathGraph]; rfl
        _ ≤ (pathGraph 5).ediam := eccent_le_ediam
  have hnot : ¬ (pathGraph 5).IsCompSelfCentered 2 := by
    rw [isCompSelfCentered_iff]
    rintro ⟨_, h2, _⟩
    rw [hed] at h2
    exact absurd h2 (by decide)
  have hgd : (pathGraph 5).diam = 4 := by simp [SimpleGraph.diam, hed]
  have hgr : (pathGraph 5).radius.toNat = 2 := by
    simpa using toNat_radius_pathGraph (n := 5) (by decide)
  have hced_le : (pathGraph 5)ᶜ.ediam ≤ 2 := by
    have hcom : ∀ a b : Fin 5, a ≠ b → ¬ (pathGraph 5)ᶜ.Adj a b →
        ∃ w : Fin 5, (pathGraph 5)ᶜ.Adj a w ∧ (pathGraph 5)ᶜ.Adj b w := by
      decide
    refine ediam_le_of_edist_le fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hadj : (pathGraph 5)ᶜ.Adj u v
      · rw [edist_eq_one_iff_adj.mpr hadj]; decide
      · obtain ⟨w, huw, hvw⟩ := hcom u v huv hadj
        exact (Walk.cons huw (Walk.cons hvw.symm Walk.nil)).edist_le
  have hc_conn : (pathGraph 5)ᶜ.Connected :=
    (pathGraph 5)ᶜ.connected_of_ediam_ne_top (ne_top_of_le_ne_top (by decide) hced_le)
  have hcd_le : (pathGraph 5)ᶜ.diam ≤ 2 := ENat.toNat_le_of_le_natCast hced_le
  have hdec : domTypeDeciderBool ⟨5, pathGraph 5⟩ = false := by
    rw [domTypeDeciderBool_def]
    have hc_true := (Computability.finGraphIsConnectedBool_eq_true_iff ⟨5, (pathGraph 5)ᶜ⟩).mpr
      hc_conn
    have hg_true := (Computability.finGraphIsConnectedBool_eq_true_iff ⟨5, pathGraph 5⟩).mpr
      hconn
    rw [hc_true, hg_true, hgd, hgr]
    simp only [Bool.not_true, Bool.false_or, Bool.true_and, Bool.or_eq_false_iff,
      decide_eq_false_iff_not]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  exact ⟨hnot, hdec, (domTypeDeciderBool_sound hnot).2 hdec⟩

/-- Positive decision witness on $K_4$: `domTypeDeciderBool ⟨4, ⊤⟩ = true` and
`Papers.arxiv_2401_02765.IsDomTypeI (⊤ : SimpleGraph (Fin 4))`. -/
theorem domTypeDeciderBool_top_fin_four :
    domTypeDeciderBool ⟨4, (⊤ : SimpleGraph (Fin 4))⟩ = true ∧
      IsDomTypeI (⊤ : SimpleGraph (Fin 4)) := by
  have hnc : ¬ (⊤ : SimpleGraph (Fin 4))ᶜ.Connected := by
    rw [compl_top]; exact not_connected_bot
  have hc_false : Computability.finGraphIsConnectedBool ⟨4, (⊤ : SimpleGraph (Fin 4))ᶜ⟩ = false :=
    Bool.eq_false_iff.mpr fun h ↦
      hnc ((Computability.finGraphIsConnectedBool_eq_true_iff _).mp h)
  have hdec : domTypeDeciderBool ⟨4, (⊤ : SimpleGraph (Fin 4))⟩ = true := by
    rw [domTypeDeciderBool_def, hc_false]; rfl
  exact ⟨hdec, isDomTypeI_top_fin_four⟩

/-- Negative decision witness on $\overline{K_4}$: `domTypeDeciderBool ⟨4, ⊥⟩ = false` and
`Papers.arxiv_2401_02765.IsDomTypeII (⊥ : SimpleGraph (Fin 4))`. -/
theorem domTypeDeciderBool_bot_fin_four :
    domTypeDeciderBool ⟨4, (⊥ : SimpleGraph (Fin 4))⟩ = false ∧
      IsDomTypeII (⊥ : SimpleGraph (Fin 4)) := by
  have hc_conn : (⊥ : SimpleGraph (Fin 4))ᶜ.Connected := by
    rw [compl_bot]; exact connected_top
  have hng : ¬ (⊥ : SimpleGraph (Fin 4)).Connected := not_connected_bot
  have hc_true : Computability.finGraphIsConnectedBool ⟨4, (⊥ : SimpleGraph (Fin 4))ᶜ⟩ = true :=
    (Computability.finGraphIsConnectedBool_eq_true_iff _).mpr hc_conn
  have hg_false : Computability.finGraphIsConnectedBool ⟨4, (⊥ : SimpleGraph (Fin 4))⟩ = false :=
    Bool.eq_false_iff.mpr fun h ↦
      hng ((Computability.finGraphIsConnectedBool_eq_true_iff _).mp h)
  have hdec : domTypeDeciderBool ⟨4, (⊥ : SimpleGraph (Fin 4))⟩ = false := by
    rw [domTypeDeciderBool_def, hc_true, hg_false]; rfl
  exact ⟨hdec, isDomTypeII_bot_fin_four⟩

end Witnesses

end Papers.arxiv_2401_02765
