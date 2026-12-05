module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Andrews, Steffen Lempp, Alberto
   Marcone, Joseph S. Miller, Manlio Valenti, "A jump operator on the Weihrauch degrees",
   arXiv:2402.13163, https://arxiv.org/abs/2402.13163v2, DOI:
   https://doi.org/10.1177/22113568241309768. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13163.TotJumpLattice
public import Papers.arxiv_2402_13163.ChoiceCantor

/-!
# Co-Totality, Baire Co-Totality, and the Discontinuity Problem Versus `totJump`

This module formalizes Definition 3.20, Theorem 3.21, Corollary 3.22, Theorem 3.23, Corollary 3.24,
Proposition 3.25, Corollary 3.26, and Proposition 3.27 under standard Lean axioms for Andrews,
Lempp, Marcone, Miller, and Valenti, *A jump operator on the Weihrauch degrees*
(`arXiv:2402.13163v2`):

- Definition 3.20 (`IsCoTotal`, `IsBaireCoTotal`, `IsCoTotal.isBaireCoTotal`,
  `exists_isBaireCoTotal_not_isCoTotal`) and Theorem 3.21
  (`isBaireCoTotal_iff_forall_weihrauchReducible_totJump`,
  `isBaireCoTotal_iff_degree_le_totJumpDegree`, `IsBaireCoTotal.not_weihrauchEquiv_totJump`).
- Theorem 3.23 (`weihrauchReducible_of_disProblem_prod_weihrauchReducible_totJump`), Corollary 3.24
  (`isBaireCoTotal_of_disProblem_prod_weihrauchReducible`), and Corollary 3.22
  (`isBaireCoTotal_choiceNat`, `isBaireCoTotal_choiceCantor`,
  `not_weihrauchEquiv_choiceNat_totJump`, `not_weihrauchEquiv_choiceCantor_totJump`).
- Proposition 3.25 (`not_isBaireCoTotal_disProblem`), Corollary 3.26
  (`not_weihrauchReducible_disProblem_prod_self`), and Proposition 3.27
  (`isJoinIrreducibleProblem_disProblem`, `isJoinIrreducibleDegree_disProblem`).

## Main declarations

- `Papers.arxiv_2402_13163.IsCoTotal`, `Papers.arxiv_2402_13163.IsBaireCoTotal`,
  `Papers.arxiv_2402_13163.exists_isBaireCoTotal_not_isCoTotal`.
- `Papers.arxiv_2402_13163.isBaireCoTotal_iff_forall_weihrauchReducible_totJump`,
  `Papers.arxiv_2402_13163.isBaireCoTotal_iff_degree_le_totJumpDegree`,
  `Papers.arxiv_2402_13163.IsBaireCoTotal.not_weihrauchEquiv_totJump`.
- `Papers.arxiv_2402_13163.weihrauchReducible_of_disProblem_prod_weihrauchReducible_totJump`,
  `Papers.arxiv_2402_13163.isBaireCoTotal_of_disProblem_prod_weihrauchReducible`.
- `Papers.arxiv_2402_13163.not_weihrauchEquiv_choiceNat_totJump`,
  `Papers.arxiv_2402_13163.not_weihrauchEquiv_choiceCantor_totJump`,
  `Papers.arxiv_2402_13163.not_isBaireCoTotal_disProblem`,
  `Papers.arxiv_2402_13163.not_weihrauchReducible_disProblem_prod_self`,
  `Papers.arxiv_2402_13163.isJoinIrreducibleProblem_disProblem`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`, Section 3
  `\label{sec:tot-jump}`, lines 1075–1264): Definition 3.20, counterexample (line 1082),
  Theorem 3.21 (`\thlabel{thm:co-total_char}`), Corollary 3.22 (`\thlabel{thm:CN_notin_ran(tj)}`),
  Theorem 3.23 (`\thlabel{thm:dis_x_g}`), Corollary 3.24 (`\thlabel{thm:product_dis}`),
  Proposition 3.25, Corollary 3.26, and Proposition 3.27 (`\thlabel{thm:dis_join_irreducible}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

open Weihrauch Computability

section Helpers

private lemma isType2Computable_some_comp {f g : (ℕ → ℕ) → (ℕ → ℕ)}
    (hg : IsType2Computable (fun p ↦ Part.some (g p)))
    (hf : IsType2Computable (fun p ↦ Part.some (f p))) :
    IsType2Computable (fun p ↦ Part.some (g (f p))) := by
  simpa only [Part.bind_some] using hg.comp hf

private lemma isType2Computable_comp_some (F : (ℕ → ℕ) →. (ℕ → ℕ))
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hF : IsType2Computable F)
    (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ F (g p)) := by
  have heq : (fun p ↦ (Part.some (g p)).bind fun x ↦ F x) = fun p ↦ F (g p) :=
    funext fun p ↦ Part.bind_some (g p) F
  exact heq ▸ hF.comp hg

private lemma isType2Computable_map_some {f : (ℕ → ℕ) → (ℕ → ℕ)} {G : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hf : IsType2Computable (fun q ↦ Part.some (f q))) (hG : IsType2Computable G) :
    IsType2Computable (fun p ↦ (G p).map f) := by
  have h := hf.comp hG
  rwa [show (fun p ↦ (G p).bind fun q ↦ Part.some (f q)) = fun p ↦ (G p).map f from
    funext fun _ ↦ Part.ext fun _ ↦ by simp [eq_comm]] at h

private lemma isType2Computable_tail2 :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (tailStream (tailStream p))) :=
  isType2Computable_some_comp isType2Computable_tailStream isType2Computable_tailStream

private lemma isType2Computable_prependTag_coord (c : ℕ)
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ Part.some (prependTag (p c) (g p))) := by
  have hstep : IsType2Computable (fun u : ℕ → ℕ ↦ Part.some (prependTag (u 0) (sndStream u))) := by
    let gStep : List ℕ → ℕ → ℕ := fun w i ↦
      if i = 0 then w.getD 0 0 else w.getD (2 * (i - 1) + 1) 0
    have hgStep : Computable₂ gStep :=
      (computable_ite_prop (computable_eq.comp Computable.snd (Computable.const 0))
        (computable_list_getD0.comp Computable.fst (Computable.const 0))
        (computable_list_getD0.comp Computable.fst
          (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
            (Computable.pred.comp Computable.snd))))).to₂
    refine isType2Computable_bounded (bound := fun i ↦ 2 * i + 2)
      (Computable.succ.comp (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
        Computable.id))) hgStep fun u i ↦ ?_
    cases i with
    | zero =>
      dsimp only [gStep]
      simp only [↓reduceIte, getD_prefixWord u (by omega : 0 < 2) 0, prependTag_zero]
    | succ m =>
      dsimp only [gStep]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        getD_prefixWord u (by omega : 2 * m + 1 < 2 * (m + 1) + 2) 0,
        prependTag_succ, sndStream_apply]
  have hpre := isType2Computable_some_pair (isType2Computable_precomp (Computable.const c)) hg
  have heq : (fun p : ℕ → ℕ ↦ Part.some (prependTag (pairStream (fun _ ↦ p c) (g p) 0)
        (sndStream (pairStream (fun _ ↦ p c) (g p))))) =
      fun p : ℕ → ℕ ↦ Part.some (prependTag (p c) (g p)) := by
    funext p; rw [pairStream_two_mul _ _ 0, sndStream_pairStream]
  exact heq ▸ isType2Computable_some_comp hstep hpre

private lemma isType2Computable_evalType2_coord (c : ℕ)
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p : ℕ → ℕ ↦ evalType2 (p c) (g p)) := by
  have hut : IsType2Computable (fun x : ℕ → ℕ ↦ evalType2 (x 0) (tailStream x)) :=
    (funext univType2_def : univType2 = fun x : ℕ → ℕ ↦ evalType2 (x 0) (tailStream x)) ▸
      isType2Computable_univType2
  simpa only [prependTag_zero, tailStream_prependTag] using
    isType2Computable_comp_some _ hut (isType2Computable_prependTag_coord c hg)

private lemma exists_baire_problem_degree_eq (d : WeihrauchDegree) :
    ∃ f : Problem (ℕ → ℕ) (ℕ → ℕ), f.degree = d :=
  Quotient.inductionOn' d fun f ↦
    ⟨f, Quotient.sound (s := baireWeihrauchSetoid) (weihrauchEquiv_toBaire f).symm⟩

end Helpers

section CoTotality

/-- **Definition 3.20(1)** (`jump.tex:1075-1078`): a computational problem $f$ is *co-total* if for
every computational problem $g$ on represented spaces, $f \le_{\mathrm{W}} \mathsf{T}g \iff
f \le_{\mathrm{W}} g$. -/
def IsCoTotal {X Y : Type*} (f : Problem X Y) : Prop :=
  ∀ (U V : Type) (g : Problem U V), WeihrauchReducible f (totalize g) ↔ WeihrauchReducible f g

/-- **Definition 3.20(2)** (`jump.tex:1079-1080`): a computational problem $f$ is *Baire co-total*
if for every Baire-space problem $g : \subseteq \mathbb{N}^\mathbb{N} \rightrightarrows
\mathbb{N}^\mathbb{N}$ (`g.ρX = Representation.idBaire`, `g.ρY = Representation.idBaire`),
$f \le_{\mathrm{W}} \mathsf{T}g \iff f \le_{\mathrm{W}} g$. -/
def IsBaireCoTotal {X Y : Type*} (f : Problem X Y) : Prop :=
  ∀ g : Problem (ℕ → ℕ) (ℕ → ℕ),
    g.ρX = Representation.idBaire → g.ρY = Representation.idBaire →
      (WeihrauchReducible f (totalize g) ↔ WeihrauchReducible f g)

/-- Every co-total problem is Baire co-total. -/
theorem IsCoTotal.isBaireCoTotal {X Y : Type*} {f : Problem X Y} (hf : IsCoTotal f) :
    IsBaireCoTotal f :=
  fun g _ _ ↦ hf (ℕ → ℕ) (ℕ → ℕ) g

/-- `IsBaireCoTotal` is preserved under computable Weihrauch equivalence. -/
theorem IsBaireCoTotal.congr {X Y U V : Type*} {f : Problem X Y} {h : Problem U V}
    (hf : IsBaireCoTotal f) (heq : WeihrauchEquiv f h) :
    IsBaireCoTotal h :=
  fun g hgX hgY ↦
    ⟨fun hred ↦ heq.2.trans ((hf g hgX hgY).mp (heq.1.trans hred)),
      fun hred ↦ hred.trans (weihrauchReducible_totalize g)⟩

/-- Counterexample (`jump.tex:1082`): Baire co-totality is strictly weaker than co-totality; the
problem $f(0^\mathbb{N}) := \mathrm{noncomputableStreams}$ is Baire co-total but not co-total. -/
theorem exists_isBaireCoTotal_not_isCoTotal :
    ∃ f : Problem (ℕ → ℕ) (ℕ → ℕ),
      f.ρX = Representation.idBaire ∧ f.ρY = Representation.idBaire ∧
      IsBaireCoTotal f ∧ ¬ IsCoTotal f := by
  let f : Problem (ℕ → ℕ) (ℕ → ℕ) :=
    ofBaireMulti ⟨fun p ↦ {q : ℕ → ℕ | p = (fun _ ↦ 0) ∧ q ∈ noncomputableStreams}⟩
  refine ⟨f, ofBaireMulti_ρX _, ofBaireMulti_ρY _,
    fun g hgX hgY ↦ ⟨fun hred ↦ ?_, fun h ↦ h.trans (weihrauchReducible_totalize g)⟩,
    fun hcotot ↦ ?_⟩
  · obtain ⟨Φ, Ψ, hcΦ, hcΨ, hpt⟩ :=
      (weihrauchReducible_baire_iff (ofBaireMulti_ρX _) (ofBaireMulti_ρY _)
        (by simp [hgX]) (by simp [hgY])).mp hred
    refine (weihrauchReducible_baire_iff (ofBaireMulti_ρX _) (ofBaireMulti_ρY _) hgX hgY).mpr
      ⟨Φ, Ψ, hcΦ, hcΨ, fun p hp ↦ ?_⟩
    have hp' : ∃ q₀ : ℕ → ℕ, p = (fun _ ↦ 0) ∧ q₀ ∈ noncomputableStreams := by
      rwa [Problem.dom_eq, Multifunction.mem_dom_iff, Set.nonempty_def,
        ofBaireMulti_toMultifunction] at hp
    obtain ⟨_, rfl, _⟩ := hp'
    obtain ⟨hp', hhp', _, hK⟩ := hpt (fun _ ↦ 0) hp
    have hhp'_dom : hp' ∈ g.dom := by
      by_contra hndom
      have h0_mem : (fun _ : ℕ ↦ 0) ∈ (totalize g).toMultifunction hp' := by
        rw [totalize_toMultifunction_of_notMem_dom hndom]; trivial
      obtain ⟨r, hr, hr_f⟩ := hK (fun _ ↦ 0) h0_mem
      have hr_nc : r ∈ noncomputableStreams := by
        rw [ofBaireMulti_toMultifunction] at hr_f
        exact hr_f.2
      have hpz_comp : Computable (pairStream (fun _ : ℕ ↦ 0) (fun _ : ℕ ↦ 0)) := by
        have heq : pairStream (fun _ : ℕ ↦ 0) (fun _ : ℕ ↦ 0) = fun _ ↦ 0 := by
          ext k; simp [pairStream_apply]
        rw [heq]; exact Computable.const 0
      exact (mem_noncomputableStreams_iff.mp hr_nc) (hcΨ.computable_of_mem hpz_comp hr)
    refine ⟨hp', hhp', hhp'_dom, fun q hq ↦ ?_⟩
    exact hK q (totalize_toMultifunction_of_mem_dom hhp'_dom ▸ hq)
  · let Y := {q : ℕ → ℕ // q ∈ noncomputableStreams}
    have : Nonempty Y := let ⟨q, hq⟩ := noncomputableStreams_nonempty; ⟨⟨q, hq⟩⟩
    let ρY : Representation Y :=
      Representation.subtype Representation.idBaire (· ∈ noncomputableStreams)
    let g : Problem (ℕ → ℕ) Y := ⟨Representation.idBaire, ρY, ⟨fun _ ↦ ∅⟩⟩
    have hf_tot : WeihrauchReducible f (totalize g) := by
      refine weihrauchReducible_iff_pointwise.mpr
        ⟨PFun.id (ℕ → ℕ), fun pr ↦ Part.some (sndStream pr), IsType2Computable.id,
          isType2Computable_sndStream, fun p x hxp ⟨q₀, hq₀_f⟩ ↦ ?_⟩
      have hxp_eq : x = p := by simpa [f] using hxp
      subst x
      have hq₀' : p = (fun _ ↦ 0) ∧ q₀ ∈ noncomputableStreams := by
        dsimp only [f] at hq₀_f; rwa [ofBaireMulti_toMultifunction] at hq₀_f
      obtain ⟨rfl, hq₀⟩ := hq₀'
      refine ⟨fun _ ↦ 0, Part.mem_some _, fun _ ↦ 0, by simp [g],
        ⟨⟨q₀, hq₀⟩, by
          rw [mem_totalize_toMultifunction_iff]
          rintro ⟨_, hmem⟩; simp [g] at hmem⟩,
        fun r y hyr _ ↦ ?_⟩
      rw [totalize_ρY] at hyr
      have hyr_id : y.1 ∈ Representation.idBaire r :=
        (Representation.mem_subtype_iff (ρ := Representation.idBaire)).mp hyr
      have hy_eq : y.1 = r := by simpa using hyr_id
      refine ⟨r, by simp, r, by simp [f], ?_⟩
      dsimp only [f]; rw [ofBaireMulti_toMultifunction]
      exact ⟨rfl, hy_eq ▸ y.2⟩
    have hf_g : WeihrauchReducible f g := (hcotot (ℕ → ℕ) Y g).mp hf_tot
    have hempty : f.dom = ∅ :=
      weihrauchReducible_emptyProblem_iff.mp
        (hf_g.trans (weihrauchReducible_emptyProblem_iff.mpr (by ext; simp [g])))
    obtain ⟨q₀, hq₀⟩ := noncomputableStreams_nonempty
    have h0_mem : (fun _ : ℕ ↦ 0) ∈ f.dom := by
      rw [Problem.dom_eq, Multifunction.mem_dom_iff]
      refine ⟨q₀, ?_⟩
      dsimp only [f]; rw [ofBaireMulti_toMultifunction]
      exact ⟨rfl, hq₀⟩
    rw [hempty] at h0_mem; exact h0_mem

/-- **Theorem 3.21** (`thm:co-total_char`, `jump.tex:1086-1105`): $f$ is Baire co-total if and only
if for every computational problem $g$, $f \le_{\mathrm{W}} \mathsf{tJ}(g) \iff f \le_{\mathrm{W}}
g$. -/
theorem isBaireCoTotal_iff_forall_weihrauchReducible_totJump {X Y : Type*} {f : Problem X Y} :
    IsBaireCoTotal f ↔
      ∀ (U V : Type) (g : Problem U V),
        WeihrauchReducible f (totJump g) ↔ WeihrauchReducible f g := by
  refine ⟨fun hf U V g ↦ ⟨fun hred ↦ ?_, fun h ↦ h.trans (weihrauchReducible_self_totJump g)⟩,
    fun hall h hhX hhY ↦ ⟨fun hred ↦ ?_, fun hred ↦ hred.trans (weihrauchReducible_totalize h)⟩⟩
  · obtain ⟨g₀, hg₀X, hg₀Y, heq_g, heq_tot⟩ :=
      exists_baire_weihrauchEquiv_and_totJump_weihrauchEquiv_totalize g
    exact ((hf g₀ hg₀X hg₀Y).mp (hred.trans heq_tot.1)).trans heq_g.1
  · exact (hall (ℕ → ℕ) (ℕ → ℕ) h).mp
      (hred.trans (weihrauchReducible_totalize_totJump_of_weihrauchReducible hhX hhY
        (WeihrauchReducible.refl h)))

/-- **Theorem 3.21** (degree form): $f$ is Baire co-total iff for every Weihrauch degree $d$,
`f.degree ≤ totJumpDegree d ↔ f.degree ≤ d`. -/
theorem isBaireCoTotal_iff_degree_le_totJumpDegree {X Y : Type*} {f : Problem X Y} :
    IsBaireCoTotal f ↔ ∀ d : WeihrauchDegree, (f.degree ≤ totJumpDegree d ↔ f.degree ≤ d) := by
  rw [isBaireCoTotal_iff_forall_weihrauchReducible_totJump]
  refine ⟨fun hall d ↦ ?_, fun hd U V g ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := exists_baire_problem_degree_eq d
    rw [totJumpDegree_degree, Problem.degree_le_degree_iff, Problem.degree_le_degree_iff]
    exact hall (ℕ → ℕ) (ℕ → ℕ) g
  · have hdeg := hd g.degree
    rwa [totJumpDegree_degree, Problem.degree_le_degree_iff, Problem.degree_le_degree_iff] at hdeg

/-- **Theorem 3.21** (non-range consequence, `jump.tex:1089, 1104`): no Baire co-total problem is
Weihrauch equivalent to `totJump g` for any computational problem `g`. -/
theorem IsBaireCoTotal.not_weihrauchEquiv_totJump {X Y U V : Type*} {f : Problem X Y}
    (hf : IsBaireCoTotal f) (g : Problem U V) : ¬ WeihrauchEquiv f (totJump g) := by
  intro heq
  have hfg : WeihrauchReducible f g :=
    ((isBaireCoTotal_iff_forall_weihrauchReducible_totJump.mp hf)
      (ℕ → ℕ) (ℕ → ℕ) g.toBaire).mp
      (heq.1.trans (by rw [totJump_toBaire])) |>.trans (weihrauchEquiv_toBaire g).2
  exact not_weihrauchReducible_totJump_self g (heq.2.trans hfg)

/-- **Theorem 3.21**: no co-total problem is Weihrauch equivalent to `totJump g`. -/
theorem IsCoTotal.not_weihrauchEquiv_totJump {X Y U V : Type*} {f : Problem X Y}
    (hf : IsCoTotal f) (g : Problem U V) : ¬ WeihrauchEquiv f (totJump g) :=
  hf.isBaireCoTotal.not_weihrauchEquiv_totJump g

/-- **Theorem 3.21** (degree non-range form): the Weihrauch degree of a Baire co-total problem lies
outside `Set.range totJumpDegree`. -/
theorem IsBaireCoTotal.degree_notMem_range_totJumpDegree {X Y : Type*} {f : Problem X Y}
    (hf : IsBaireCoTotal f) : f.degree ∉ Set.range totJumpDegree := by
  rintro ⟨d, hd⟩
  obtain ⟨g, rfl⟩ := exists_baire_problem_degree_eq d
  rw [totJumpDegree_degree] at hd
  exact hf.not_weihrauchEquiv_totJump g (Problem.degree_eq_degree_iff.mp hd.symm)

end CoTotality

section DisAndJoinIrreducible

private lemma filterMap_range_prefix_of_le {β : Type*} {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    {g₁ g₂ : ℕ → Option β} (hg : ∀ i < L₁, g₁ i = g₂ i) :
    (List.range L₁).filterMap g₁ <+: (List.range L₂).filterMap g₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [List.range_add, List.filterMap_append,
    List.filterMap_congr fun i hi ↦ hg i (List.mem_range.mp hi)]
  exact List.prefix_append _ _

/-- **Theorem 3.23** (with Arno Pauly, `thm:dis_x_g`, `jump.tex:1178-1201`): if
$\mathsf{DIS} \times g \le_{\mathrm{W}} \mathsf{tJ}(f)$, then $g \le_{\mathrm{W}} f$. -/
theorem weihrauchReducible_of_disProblem_prod_weihrauchReducible_totJump
    {X Y U V : Type*} {g : Problem X Y} {f : Problem U V}
    (hred : WeihrauchReducible (disProblem.prod g) (totJump f)) :
    WeihrauchReducible g f := by
  have hred' : WeihrauchReducible (disProblem.prod g.toBaire) (totJump f) :=
    (weihrauchReducible_prod (WeihrauchReducible.refl disProblem)
      (weihrauchEquiv_toBaire g).2).trans hred
  obtain ⟨Φ, Ψ, hcΦ, hcΨ, hpt⟩ := weihrauchReducible_iff_pointwise.mp hred'
  have hc_diag_in : IsType2Computable (fun s : ℕ → ℕ ↦
      Part.some (pairStream (pairStream s (tailStream s)) (fun _ ↦ 0))) :=
    isType2Computable_some_pair
      (isType2Computable_some_pair IsType2Computable.id isType2Computable_tailStream)
      (IsType2Computable.const (Computable.const 0))
  obtain ⟨d₀, hd₀⟩ := exists_fixed_point_evalType2
    (F := fun d x ↦
      (Ψ (pairStream (pairStream (prependTag d x) x) (fun _ ↦ 0))).map fstStream)
    ⟨fun s ↦ (Ψ (pairStream (pairStream s (tailStream s)) (fun _ ↦ 0))).map fstStream,
      isType2Computable_map_some isType2Computable_fstStream
        (isType2Computable_comp_some Ψ hcΨ hc_diag_in),
      fun d x ↦ by simp⟩
  have hc_ux : IsType2Computable
      (fun x : ℕ → ℕ ↦ Part.some (pairStream (prependTag d₀ x) x)) :=
    isType2Computable_some_pair (isType2Computable_prependTag d₀) IsType2Computable.id
  have hcΦ_ux : IsType2Computable
      (fun x : ℕ → ℕ ↦ Φ (pairStream (prependTag d₀ x) x)) :=
    isType2Computable_comp_some Φ hcΦ hc_ux
  let Hg : (ℕ → ℕ) →. (ℕ → ℕ) :=
    fun x ↦ (Φ (pairStream (prependTag d₀ x) x)).bind
      fun y ↦ evalType2 (y 0) (tailStream (tailStream y))
  have hcHg : IsType2Computable Hg :=
    (isType2Computable_evalType2_coord 0 isType2Computable_tail2).comp hcΦ_ux
  have hcΦ_xw : IsType2Computable
      (fun xw : ℕ → ℕ ↦ Φ (pairStream (prependTag d₀ (fstStream xw)) (fstStream xw))) :=
    isType2Computable_comp_some (fun x ↦ Φ (pairStream (prependTag d₀ x) x))
      hcΦ_ux isType2Computable_fstStream
  have hc_mid_t : IsType2Computable (fun xw_y : ℕ → ℕ ↦
      evalType2 (sndStream xw_y 1)
        (pairStream (tailStream (tailStream (sndStream xw_y)))
          (sndStream (fstStream xw_y)))) := by
    have hp_arg := isType2Computable_some_pair
      (isType2Computable_some_comp isType2Computable_tail2 isType2Computable_sndStream)
      (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_fstStream)
    have htag := isType2Computable_evalType2_coord 3 hp_arg
    have heq : (fun u : ℕ → ℕ ↦ evalType2 (u 3)
          (pairStream (tailStream (tailStream (sndStream u))) (sndStream (fstStream u)))) =
        fun u : ℕ → ℕ ↦ evalType2 (sndStream u 1)
          (pairStream (tailStream (tailStream (sndStream u))) (sndStream (fstStream u))) :=
      funext fun u ↦ by rw [sndStream_apply]
    exact heq ▸ htag
  have hc_t_of_xw : IsType2Computable (fun xw : ℕ → ℕ ↦
      (IsType2Computable.id.pair hcΦ_xw |> fun _ ↦
        (PFun.id (ℕ → ℕ) xw).bind fun xw' ↦
          (Φ (pairStream (prependTag d₀ (fstStream xw)) (fstStream xw))).map
            (pairStream xw')).bind fun xw_y ↦
        evalType2 (sndStream xw_y 1)
          (pairStream (tailStream (tailStream (sndStream xw_y)))
            (sndStream (fstStream xw_y)))) :=
    hc_mid_t.comp (IsType2Computable.id.pair hcΦ_xw)
  have hcΨ_in : IsType2Computable (fun xw_t : ℕ → ℕ ↦
      (Ψ (pairStream (pairStream (prependTag d₀ (fstStream (fstStream xw_t)))
        (fstStream (fstStream xw_t))) (sndStream xw_t))).map sndStream) :=
    isType2Computable_map_some isType2Computable_sndStream
      (isType2Computable_comp_some Ψ hcΨ
        (isType2Computable_some_pair
          (isType2Computable_some_comp hc_ux
            (isType2Computable_some_comp isType2Computable_fstStream
              isType2Computable_fstStream))
          isType2Computable_sndStream))
  let Kg := fun xw : ℕ → ℕ ↦
    ((PFun.id (ℕ → ℕ) xw).bind fun xw₁ ↦
      (((PFun.id (ℕ → ℕ) xw).bind fun xw' ↦
        (Φ (pairStream (prependTag d₀ (fstStream xw)) (fstStream xw))).map
          (pairStream xw')).bind fun xw_y ↦
          evalType2 (sndStream xw_y 1)
            (pairStream (tailStream (tailStream (sndStream xw_y)))
              (sndStream (fstStream xw_y)))).map (pairStream xw₁)).bind fun xw_t ↦
      (Ψ (pairStream (pairStream (prependTag d₀ (fstStream (fstStream xw_t)))
        (fstStream (fstStream xw_t))) (sndStream xw_t))).map sndStream
  have hcKg : IsType2Computable Kg := hcΨ_in.comp (IsType2Computable.id.pair hc_t_of_xw)
  refine weihrauchReducible_toBaire_left.mp (weihrauchReducible_toBaire_right.mp
    ((weihrauchReducible_baire_iff (Problem.toBaire_ρX g) (Problem.toBaire_ρY g)
      (Problem.toBaire_ρX f) (Problem.toBaire_ρY f)).mpr ⟨Hg, Kg, hcHg, hcKg, fun x hx ↦ ?_⟩))
  obtain ⟨z₀, hz₀⟩ := hx
  let u := prependTag d₀ x
  obtain ⟨q_dis, hq_dis⟩ : (disProblem.toMultifunction u).Nonempty := by
    rw [← Multifunction.mem_dom_iff, disProblem_toMultifunction_dom]; trivial
  have hux_rep : (u, x) ∈ (disProblem.prod g.toBaire).ρX (pairStream u x) := by
    rw [Problem.prod_ρX, Representation.mem_prod_iff, disProblem_ρX, Problem.toBaire_ρX,
      ← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq]
    simp
  obtain ⟨y, hyΦ, y', hy'y, -, hK⟩ := hpt hux_rep ⟨(q_dis, z₀), ⟨hq_dis, hz₀⟩⟩
  have hy_eq : y' = y := by simpa using hy'y
  subst y'
  have hval : totJumpValid f (y 0) (y 1) (tailStream (tailStream y)) := by
    by_contra hnv
    have h0_mem : (fun _ : ℕ ↦ 0) ∈ (totJump f).toMultifunction y :=
      mem_totJump_toMultifunction_iff.mpr fun hv ↦ (hnv hv).elim
    obtain ⟨qz, hqzΨ, qy, hqy_rep, hqy_rel⟩ :=
      hK (by simp : (fun _ ↦ 0) ∈ (totJump f).ρY (fun _ ↦ 0)) h0_mem
    obtain ⟨hq1_rep, _⟩ := Representation.mem_prod_iff.mp hqy_rep
    rw [disProblem_ρY, ← fstStream_eq_evenSubseq, Representation.mem_idBaire_iff] at hq1_rep
    have hq_not : fstStream qz ∉ univType2 u :=
      mem_disProblem_toMultifunction_iff.mp (hq1_rep ▸ hqy_rel.1)
    have hq_in : fstStream qz ∈ univType2 u := by
      rw [univType2_prependTag, hd₀]
      exact (Part.mem_map_iff _).mpr ⟨qz, hqzΨ, rfl⟩
    exact hq_not hq_in
  obtain ⟨⟨r, hr, hr_dom⟩, hdom_i⟩ := totJumpValid_iff.mp hval
  refine ⟨r, Part.mem_bind_iff.mpr ⟨y, hyΦ, hr⟩, hr_dom, fun w hw ↦ ?_⟩
  obtain ⟨t, ht⟩ := Part.dom_iff_mem.mp (hdom_i r hr w hw)
  have ht_tot : t ∈ (totJump f).toMultifunction y :=
    mem_totJump_toMultifunction_iff.mpr fun _ ↦ ⟨r, hr, w, hw, ht⟩
  obtain ⟨qz, hqzΨ, qy, hqy_rep, hqy_rel⟩ := hK (by simp : t ∈ (totJump f).ρY t) ht_tot
  obtain ⟨_, hq2_rep⟩ := Representation.mem_prod_iff.mp hqy_rep
  rw [Problem.toBaire_ρY, ← sndStream_eq_oddSubseq, Representation.mem_idBaire_iff] at hq2_rep
  refine ⟨sndStream qz, ?_, hq2_rep ▸ hqy_rel.2⟩
  dsimp only [Kg]
  have ht_mid : t ∈ (((PFun.id (ℕ → ℕ) (pairStream x w)).bind fun xw' ↦
        (Φ (pairStream (prependTag d₀ (fstStream (pairStream x w)))
          (fstStream (pairStream x w)))).map (pairStream xw')).bind fun xw_y ↦
      evalType2 (sndStream xw_y 1)
        (pairStream (tailStream (tailStream (sndStream xw_y)))
          (sndStream (fstStream xw_y)))) := by
    refine Part.mem_bind_iff.mpr ⟨pairStream (pairStream x w) y,
      Part.mem_bind_iff.mpr ⟨pairStream x w, Part.mem_some _,
        (Part.mem_map_iff _).mpr ⟨y, by simpa using hyΦ, rfl⟩⟩, ?_⟩
    simpa only [sndStream_pairStream, fstStream_pairStream] using ht
  refine Part.mem_bind_iff.mpr ⟨pairStream (pairStream x w) t,
    Part.mem_bind_iff.mpr ⟨pairStream x w, Part.mem_some _,
      (Part.mem_map_iff _).mpr ⟨t, ht_mid, rfl⟩⟩, ?_⟩
  simp only [fstStream_pairStream, sndStream_pairStream]
  exact (Part.mem_map_iff _).mpr ⟨qz, hqzΨ, rfl⟩

/-- **Corollary 3.24** (`thm:product_dis`, `jump.tex:1203-1206`): if
$\mathsf{DIS} \times g \le_{\mathrm{W}} g$, then $g$ is Baire co-total. -/
theorem isBaireCoTotal_of_disProblem_prod_weihrauchReducible {X Y : Type*} {g : Problem X Y}
    (hprod : WeihrauchReducible (disProblem.prod g) g) :
    IsBaireCoTotal g :=
  isBaireCoTotal_iff_forall_weihrauchReducible_totJump.mpr fun _ _ f ↦
    ⟨fun hgf ↦ weihrauchReducible_of_disProblem_prod_weihrauchReducible_totJump
        (hprod.trans hgf),
      fun hgf ↦ hgf.trans (weihrauchReducible_self_totJump f)⟩

/-- **Corollary 3.24** (non-range form): if $\mathsf{DIS} \times g \le_{\mathrm{W}} g$, then $g$ is
not in the range of `totJump`. -/
theorem not_weihrauchEquiv_totJump_of_disProblem_prod_weihrauchReducible
    {X Y U V : Type*} {g : Problem X Y}
    (hprod : WeihrauchReducible (disProblem.prod g) g) (f : Problem U V) :
    ¬ WeihrauchEquiv g (totJump f) :=
  (isBaireCoTotal_of_disProblem_prod_weihrauchReducible hprod).not_weihrauchEquiv_totJump f

/-- `choiceNat` is Baire co-total (`jump.tex:1107, 1209`). -/
theorem isBaireCoTotal_choiceNat : IsBaireCoTotal choiceNat :=
  isBaireCoTotal_of_disProblem_prod_weihrauchReducible weihrauchReducible_disProblem_prod_choiceNat

/-- `choiceCantor` is Baire co-total (`jump.tex:1107, 1209`). -/
theorem isBaireCoTotal_choiceCantor : IsBaireCoTotal choiceCantor :=
  isBaireCoTotal_of_disProblem_prod_weihrauchReducible
    weihrauchReducible_disProblem_prod_choiceCantor

/-- **Corollary 3.22(1)** (`thm:CN_notin_ran(tj)`, `jump.tex:1109-1111`): $\mathsf{C}_{\mathbb{N}}$
is not Weihrauch equivalent to `totJump f` for any computational problem `f`. -/
theorem not_weihrauchEquiv_choiceNat_totJump {X Y : Type*} (f : Problem X Y) :
    ¬ WeihrauchEquiv choiceNat (totJump f) :=
  isBaireCoTotal_choiceNat.not_weihrauchEquiv_totJump f

/-- **Corollary 3.22(2)** (`thm:CN_notin_ran(tj)`, `jump.tex:1109-1111`):
$\mathsf{C}_{2^\mathbb{N}}$ is not Weihrauch equivalent to `totJump f` for any computational
problem `f`. -/
theorem not_weihrauchEquiv_choiceCantor_totJump {X Y : Type*} (f : Problem X Y) :
    ¬ WeihrauchEquiv choiceCantor (totJump f) :=
  isBaireCoTotal_choiceCantor.not_weihrauchEquiv_totJump f

/-- **Corollary 3.22(1)** (degree form): `choiceNat.degree ∉ Set.range totJumpDegree`. -/
theorem choiceNat_degree_notMem_range_totJumpDegree :
    choiceNat.degree ∉ Set.range totJumpDegree :=
  isBaireCoTotal_choiceNat.degree_notMem_range_totJumpDegree

/-- **Corollary 3.22(2)** (degree form): `choiceCantor.degree ∉ Set.range totJumpDegree`. -/
theorem choiceCantor_degree_notMem_range_totJumpDegree :
    choiceCantor.degree ∉ Set.range totJumpDegree :=
  isBaireCoTotal_choiceCantor.degree_notMem_range_totJumpDegree

/-- **Proposition 3.25** (`jump.tex:1212-1224`): $\mathsf{DIS}$ is not Baire co-total. -/
theorem not_isBaireCoTotal_disProblem : ¬ IsBaireCoTotal disProblem := by
  intro hcotot
  let X : Set (ℕ → ℕ) := {p : ℕ → ℕ | (univType2 p).Dom}
  let h : Problem (ℕ → ℕ) (ℕ → ℕ) := restrictDom disProblem X
  have htot_eq : totalize h = disProblem := by
    refine Problem.ext (by rw [totalize_ρX, restrictDom_ρX])
      (by rw [totalize_ρY, restrictDom_ρY]) (Multifunction.ext fun p q ↦ ?_)
    rw [mem_totalize_toMultifunction_iff, mem_disProblem_toMultifunction_iff]
    simp only [h, restrictDom_dom, disProblem_dom, Set.inter_univ,
      mem_restrictDom_toMultifunction_iff, mem_disProblem_toMultifunction_iff]
    refine ⟨fun himp hmem ↦ (himp (Part.dom_iff_mem.mpr ⟨q, hmem⟩)).2 hmem,
      fun hnot hpX ↦ ⟨hpX, hnot⟩⟩
  have hh_id : WeihrauchReducible h Problem.idBaire := by
    let R : (ℕ → ℕ) →. (ℕ → ℕ) := fun p ↦ (univType2 p).map fun u i ↦ u i + 1
    have hcR : IsType2Computable R :=
      isType2Computable_map_some (isType2Computable_mapCoord Computable.succ)
        isType2Computable_univType2
    refine weihrauchReducible_idBaire_iff_exists_isPartialRealizer.mpr ⟨R, hcR, ?_⟩
    rw [Problem.isPartialRealizer_iff]
    intro p x hxp hne
    have hxp_eq : x = p := by simpa [h] using hxp
    subst x
    rcases hne with ⟨q₀, hq₀_h⟩
    obtain ⟨hxX, _⟩ := mem_restrictDom_toMultifunction_iff.mp hq₀_h
    obtain ⟨u, hu⟩ := Part.dom_iff_mem.mp hxX
    refine ⟨fun i ↦ u i + 1, (Part.mem_map_iff _).mpr ⟨u, hu, rfl⟩,
      fun i ↦ u i + 1, by simp [h],
      mem_restrictDom_toMultifunction_iff.mpr ⟨hxX, mem_disProblem_toMultifunction_iff.mpr
        fun hmem ↦ ?_⟩⟩
    have heq := congrFun (Part.mem_unique hu hmem) 0
    omega
  have hdis_h : WeihrauchReducible disProblem h :=
    (hcotot h (by rw [restrictDom_ρX, disProblem_ρX])
      (by rw [restrictDom_ρY, disProblem_ρY])).mp
      (htot_eq ▸ WeihrauchReducible.refl disProblem)
  exact weihrauchStrictLt_idBaire_disProblem.2 (hdis_h.trans hh_id)

/-- $\mathsf{DIS}$ is not co-total. -/
theorem not_isCoTotal_disProblem : ¬ IsCoTotal disProblem :=
  fun h ↦ not_isBaireCoTotal_disProblem h.isBaireCoTotal

/-- **Corollary 3.26** (`jump.tex:1228-1230`):
$\mathsf{DIS} \times \mathsf{DIS} \not\le_{\mathrm{W}} \mathsf{DIS}$. -/
theorem not_weihrauchReducible_disProblem_prod_self :
    ¬ WeihrauchReducible (disProblem.prod disProblem) disProblem :=
  fun h ↦ not_isBaireCoTotal_disProblem (isBaireCoTotal_of_disProblem_prod_weihrauchReducible h)

private def firstOneIdxDis (w : List ℕ) : Option ℕ :=
  ((List.range w.length).filterMap fun s ↦ if w[s]? = some 1 then some s else none).head?

private def firstOneAndTailStep (w : List ℕ) (k : ℕ) : Option ℕ :=
  (firstOneIdxDis w).bind fun t ↦ if k = 0 then some t else w[t + k]?

private lemma isPrefixConsistent_firstOneAndTailStep :
    IsPrefixConsistent firstOneAndTailStep := by
  have hmono : ∀ {u v : List ℕ} {s : ℕ}, u <+: v →
      firstOneIdxDis u = some s → firstOneIdxDis v = some s := fun {u v s} huv hs ↦ by
    obtain ⟨zs, hzs⟩ := filterMap_range_prefix_of_le
      (g₁ := fun a ↦ if u[a]? = some 1 then some a else none)
      (g₂ := fun a ↦ if v[a]? = some 1 then some a else none)
      huv.length_le fun j hj ↦ by
        rcases huv with ⟨r, rfl⟩; rw [List.getElem?_append_left hj]
    dsimp only [firstOneIdxDis] at hs ⊢; rw [← hzs]
    cases hxs : (List.range u.length).filterMap
        (fun a ↦ if u[a]? = some 1 then some a else none) with
    | nil => simp [hxs] at hs
    | cons a _ => simpa [hxs] using hs
  refine isPrefixConsistent_iff.mpr fun u v huv k b hb ↦ ?_
  obtain ⟨t, ht, hk⟩ := Option.bind_eq_some_iff.mp hb
  rw [firstOneAndTailStep, hmono huv ht, Option.bind_some]
  cases k with
  | zero => exact hk
  | succ d =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte] at hk ⊢
    obtain ⟨hln, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    exact List.prefix_iff_getElem?.mp huv (t + (d + 1)) hln

private lemma firstOneAndTail_zerosPad (j : ℕ) (p : ℕ → ℕ) :
    evalWordMachine (wordMachineOfStep firstOneAndTailStep) (zerosPad j (prependTag 1 p)) =
      Part.some (prependTag j p) := by
  let y := zerosPad j (prependTag 1 p)
  have hbase : firstOneIdxDis (prefixWord y (j + 1)) = some j := by
    have hpre : (List.range j).filterMap
        (fun s ↦ if (prefixWord y (j + 1))[s]? = some 1 then some s else none) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro s hs; rw [List.mem_range] at hs
      rw [getElem?_prefixWord y (by omega : s < j + 1)]
      simp [y, hs]
    dsimp only [firstOneIdxDis]
    rw [length_prefixWord, List.range_succ, List.filterMap_append, hpre, List.nil_append]
    simp only [List.filterMap_cons, List.filterMap_nil]
    rw [getElem?_prefixWord y (Nat.lt_succ_self j)]
    simp [y]
  have hpc := isPrefixConsistent_iff.mp isPrefixConsistent_firstOneAndTailStep
  have hmono : ∀ {n s : ℕ}, firstOneIdxDis (prefixWord y n) = some s → s = j := fun {n s} hs ↦ by
    have hle1 : n ≤ max n (j + 1) := le_max_left _ _
    have hle2 : j + 1 ≤ max n (j + 1) := le_max_right _ _
    have h1 := Option.bind_eq_some_iff.mp
      (hpc ((prefixWord_isPrefix_iff (p := y)).mpr hle1) (k := 0) (b := s)
        (by simp [firstOneAndTailStep, hs]))
    have h2 := Option.bind_eq_some_iff.mp
      (hpc ((prefixWord_isPrefix_iff (p := y)).mpr hle2) (k := 0) (b := j)
        (by simp [firstOneAndTailStep, hbase]))
    obtain ⟨s₁, hs₁, he₁⟩ := h1
    simp only [↓reduceIte, Option.some.injEq] at he₁; subst he₁
    obtain ⟨s₂, hs₂, he₂⟩ := h2
    simp only [↓reduceIte, Option.some.injEq] at he₂; subst he₂
    exact Option.some.inj (hs₁.symm.trans hs₂)
  refine Part.ext fun q ↦ ?_
  rw [isPrefixConsistent_firstOneAndTailStep.mem_evalWordMachine_wordMachineOfStep_iff,
    Part.mem_some_iff, funext_iff]
  refine ⟨fun hall k ↦ ?_, fun hq k ↦ ?_⟩
  · obtain ⟨n, hn⟩ := hall k
    obtain ⟨t, ht, hk⟩ := Option.bind_eq_some_iff.mp hn
    have htj : t = j := hmono ht
    subst t
    cases k with
    | zero => simp at hk; simpa using hk.symm
    | succ d =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte] at hk
      obtain ⟨_, hval⟩ := List.getElem?_eq_some_iff.mp hk
      rw [getElem_prefixWord, zerosPad_apply, ite_eq_right_iff.mpr (by omega),
        show j + (d + 1) - j = d + 1 by omega, prependTag_succ] at hval
      simpa using hval.symm
  · cases k with
    | zero =>
      refine ⟨j + 1, ?_⟩
      rw [hq 0, prependTag_zero, firstOneAndTailStep, hbase]; rfl
    | succ d =>
      let N := j + d + 2
      have hbaseN : firstOneIdxDis (prefixWord y N) = some j := by
        have h := hpc ((prefixWord_isPrefix_iff (p := y)).mpr (by omega : j + 1 ≤ N))
          (k := 0) (b := j) (by simp [firstOneAndTailStep, hbase])
        obtain ⟨s, hs, he⟩ := Option.bind_eq_some_iff.mp h
        simp only [↓reduceIte, Option.some.injEq] at he; exact he ▸ hs
      refine ⟨N, ?_⟩
      rw [hq (d + 1), prependTag_succ, firstOneAndTailStep, hbaseN, Option.bind_some]
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      rw [getElem?_prefixWord y (by omega : j + (d + 1) < N),
        show y = zerosPad j (prependTag 1 p) from rfl,
        zerosPad_apply, ite_eq_right_iff.mpr (by omega),
        show j + (d + 1) - j = d + 1 by omega, prependTag_succ]

/-- **Proposition 3.27** (`thm:dis_join_irreducible`, `jump.tex:1250-1259`): $\mathsf{DIS}$ is
join-irreducible. -/
theorem isJoinIrreducibleProblem_disProblem : IsJoinIrreducibleProblem disProblem := by
  have hc_fo : Computable firstOneIdxDis :=
    computable_list_head?.comp
      (computable_list_filterMap (computable_list_range.comp Computable.list_length)
        (computable_ite_prop
          (computable_eq.comp (Computable.list_getElem?.comp Computable.fst Computable.snd)
            (Computable.const (some 1)))
          (Computable.option_some.comp Computable.snd) (Computable.const none)).to₂)
  have hc_step : Computable₂ firstOneAndTailStep :=
    (Computable.option_bind (hc_fo.comp Computable.fst)
      (computable_ite_prop
        (computable_eq.comp (Computable.snd.comp Computable.fst) (Computable.const 0))
        (Computable.option_some.comp Computable.snd)
        (Computable.list_getElem?.comp (Computable.fst.comp Computable.fst)
          (computable_nat_add.comp Computable.snd (Computable.snd.comp Computable.fst)))).to₂).to₂
  have hc_fot : IsType2Computable (evalWordMachine (wordMachineOfStep firstOneAndTailStep)) :=
    IsType2Computable.of_step hc_step isPrefixConsistent_firstOneAndTailStep
      fun _ _ ↦ isPrefixConsistent_firstOneAndTailStep.mem_evalWordMachine_wordMachineOfStep_iff
  obtain ⟨e, he⟩ := exists_evalType2_eq (isType2Computable_univType2.comp hc_fot)
  obtain ⟨padIdx, _, hpad⟩ := exists_primrec_index_gt_of_family (α := Unit)
    (F := fun _ ↦ univType2)
    ⟨fun s ↦ univType2 (tailStream s),
      isType2Computable_comp_some _ isType2Computable_univType2 isType2Computable_tailStream,
      fun _ _ ↦ by simp⟩
  refine isJoinIrreducibleProblem_iff.mpr ⟨by simp, fun g₀ g₁ heqv ↦ ?_⟩
  have hred : WeihrauchReducible disProblem (g₀.toBaire.coprod g₁.toBaire) :=
    heqv.1.trans (coprod_weihrauchReducible_iff.mpr
      ⟨(weihrauchEquiv_toBaire g₀).1.trans (weihrauchReducible_coprod_left _ _),
       (weihrauchEquiv_toBaire g₁).1.trans (weihrauchReducible_coprod_right _ _)⟩)
  have hdis_ne : ∀ u : ℕ → ℕ, (disProblem.toMultifunction u).Nonempty := fun u ↦ by
    rw [← Multifunction.mem_dom_iff, disProblem_toMultifunction_dom]; trivial
  obtain ⟨H, K, hcH, hcK, hpt⟩ := weihrauchReducible_iff_pointwise.mp hred
  let p₀ : ℕ → ℕ := prependTag e (fun _ ↦ 0)
  obtain ⟨r₀, hr₀, s₀, hs₀, -, -⟩ := hpt (by simp : p₀ ∈ disProblem.ρX p₀) (hdis_ne p₀)
  obtain ⟨m, hm⟩ := hcH.isType2Continuous.exists_cylinder_eq_of_mem hr₀ 1
  let h := padIdx () m
  obtain ⟨hm_lt, hh_univ⟩ := hpad () m
  let Φb (p : ℕ → ℕ) : ℕ → ℕ := prependTag e (zerosPad h (prependTag 1 p))
  have hcΦb : IsType2Computable (fun p ↦ Part.some (Φb p)) :=
    isType2Computable_some_comp (g := prependTag e) (f := fun p ↦ zerosPad h (prependTag 1 p))
      (isType2Computable_prependTag e)
      (isType2Computable_some_comp (g := zerosPad h) (f := prependTag 1)
        (isType2Computable_zerosPad h) (isType2Computable_prependTag 1))
  have hΦb_cyl : ∀ p : ℕ → ℕ, Φb p ∈ PiNat.cylinder p₀ m := fun p ↦
    PiNat.mem_cylinder_iff.mpr fun j hj ↦ by
      cases j with
      | zero => simp [Φb, p₀]
      | succ d => simp [Φb, p₀, show d < h by omega]
  have hΦb_univ : ∀ p : ℕ → ℕ, univType2 (Φb p) = univType2 p := fun p ↦ by
    dsimp only [Φb]
    rw [univType2_prependTag, he]
    dsimp only
    rw [firstOneAndTail_zerosPad, Part.bind_some, univType2_prependTag, hh_univ]
  let H' : (ℕ → ℕ) →. (ℕ → ℕ) := fun p ↦ (H (Φb p)).map tailStream
  have hcH' : IsType2Computable H' :=
    isType2Computable_map_some isType2Computable_tailStream
      (isType2Computable_comp_some H hcH hcΦb)
  let Ktag (b : ℕ) : (ℕ → ℕ) →. (ℕ → ℕ) := fun pv ↦
    K (pairStream (Φb (fstStream pv)) (prependTag b (sndStream pv)))
  have hcKtag : ∀ b : ℕ, IsType2Computable (Ktag b) := fun b ↦
    isType2Computable_comp_some K hcK
      (isType2Computable_some_pair
        (isType2Computable_some_comp (g := Φb) (f := fstStream) hcΦb isType2Computable_fstStream)
        (isType2Computable_some_comp (g := prependTag b) (f := sndStream)
          (isType2Computable_prependTag b) isType2Computable_sndStream))
  rcases Representation.mem_sum_iff.mp hs₀ with ⟨hr₀_tag, _, _, _⟩ | ⟨hr₀_tag, _, _, _⟩
  · left
    have hred₀ : WeihrauchReducible disProblem g₀ := by
      refine (weihrauchReducible_iff_pointwise.mpr
        ⟨H', Ktag 0, hcH', hcKtag 0, fun p p' hpp' _ ↦ ?_⟩).trans (weihrauchEquiv_toBaire g₀).2
      have hpp'_eq : p' = p := by simpa using hpp'
      subst p'
      obtain ⟨r, hr, s, hsr, hnes, hK⟩ := hpt (by simp : Φb p ∈ disProblem.ρX (Φb p)) (hdis_ne _)
      have hr0 : r 0 = 0 := (hm (Φb p) (hΦb_cyl p) r hr 0 Nat.zero_lt_one).trans hr₀_tag
      rcases (by simpa [← tailStream_eq_tailSeq] using hsr :
          (r 0 = 0 ∧ s = Sum.inl (tailStream r)) ∨ (r 0 = 1 ∧ s = Sum.inr (tailStream r))) with
        ⟨_, rfl⟩ | ⟨hr1, _⟩
      · obtain ⟨_, v₀, hv₀, _⟩ := hnes
        refine ⟨tailStream r, (Part.mem_map_iff _).mpr ⟨r, hr, rfl⟩,
          tailStream r, by simp, ⟨v₀, hv₀⟩, fun t₀ v₀' hv₀t hv₀u ↦ ?_⟩
        have hv₀t_eq : v₀' = t₀ := by simpa using hv₀t
        subst v₀'
        obtain ⟨q, hq, y, hyq, hy_dis⟩ :=
          @hK (prependTag 0 t₀) (Sum.inl t₀) (by simp) (by simpa using hv₀u)
        have hyq_eq : y = q := by simpa using hyq
        subst y
        rw [mem_disProblem_toMultifunction_iff, hΦb_univ] at hy_dis
        exact ⟨q, by simpa [Ktag] using hq, q, by simp,
          mem_disProblem_toMultifunction_iff.mpr hy_dis⟩
      · omega
    exact ⟨hred₀, (weihrauchReducible_coprod_left g₀ g₁).trans heqv.2⟩
  · right
    have hred₁ : WeihrauchReducible disProblem g₁ := by
      refine (weihrauchReducible_iff_pointwise.mpr
        ⟨H', Ktag 1, hcH', hcKtag 1, fun p p' hpp' _ ↦ ?_⟩).trans (weihrauchEquiv_toBaire g₁).2
      have hpp'_eq : p' = p := by simpa using hpp'
      subst p'
      obtain ⟨r, hr, s, hsr, hnes, hK⟩ := hpt (by simp : Φb p ∈ disProblem.ρX (Φb p)) (hdis_ne _)
      have hr1 : r 0 = 1 := (hm (Φb p) (hΦb_cyl p) r hr 0 Nat.zero_lt_one).trans hr₀_tag
      rcases (by simpa [← tailStream_eq_tailSeq] using hsr :
          (r 0 = 0 ∧ s = Sum.inl (tailStream r)) ∨ (r 0 = 1 ∧ s = Sum.inr (tailStream r))) with
        ⟨hr0, _⟩ | ⟨_, rfl⟩
      · omega
      · obtain ⟨_, v₁, hv₁, _⟩ := hnes
        refine ⟨tailStream r, (Part.mem_map_iff _).mpr ⟨r, hr, rfl⟩,
          tailStream r, by simp, ⟨v₁, hv₁⟩, fun t₁ v₁' hv₁t hv₁u ↦ ?_⟩
        have hv₁t_eq : v₁' = t₁ := by simpa using hv₁t
        subst v₁'
        obtain ⟨q, hq, y, hyq, hy_dis⟩ :=
          @hK (prependTag 1 t₁) (Sum.inr t₁) (by simp) (by simpa using hv₁u)
        have hyq_eq : y = q := by simpa using hyq
        subst y
        rw [mem_disProblem_toMultifunction_iff, hΦb_univ] at hy_dis
        exact ⟨q, by simpa [Ktag] using hq, q, by simp,
          mem_disProblem_toMultifunction_iff.mpr hy_dis⟩
    exact ⟨hred₁, (weihrauchReducible_coprod_right g₀ g₁).trans heqv.2⟩

/-- **Proposition 3.27** (degree form): `disProblem.degree` is join-irreducible in
`WeihrauchDegree`. -/
theorem isJoinIrreducibleDegree_disProblem : IsJoinIrreducibleDegree disProblem.degree :=
  isJoinIrreducibleDegree_degree_iff.mpr isJoinIrreducibleProblem_disProblem

end DisAndJoinIrreducible

end Papers.arxiv_2402_13163
