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

public import Papers.arxiv_2402_13163.TotJumpId
public import Papers.arxiv_2402_13163.TotJumpLattice

/-!
# Principal Ideals, Strict Intermediate Degrees, and Non-Density of the Range of $\mathsf{tJ}$

This module proves Theorem 4.10 (no nonempty principal Weihrauch ideal is closed under the
totalizing jump), Theorem 3.17 (existence of a strictly intermediate problem $f <_{\mathrm{W}} h
<_{\mathrm{W}} \mathsf{tJ}(f)$ for every $f$), and Theorem 3.18 (non-density of
$\mathrm{ran}(\mathsf{tJ})$ in the Weihrauch lattice) under standard Lean axioms for Andrews,
Lempp, Marcone, Miller, and Valenti, *A jump operator on the Weihrauch degrees*
(`arXiv:2402.13163v2`).

## Main declarations

- `Papers.arxiv_2402_13163.not_weihrauchReducible_lpoProblem_of_finite_dom`:
  $\mathrm{LPO} \not\le_{\mathrm{W}} h$ whenever $h$ is a Baire-space problem with finite domain.
- `Papers.arxiv_2402_13163.scrambleProblem`:
  scrambling problem $f_\xi(n^\frown x) = g(x)$ on $\{\, n^\frown x \mid \xi(x) = n \,\}$.
- `Papers.arxiv_2402_13163.exists_weihrauchStrictLt_and_not_weihrauchReducible_totJump`,
  `Papers.arxiv_2402_13163.exists_lt_and_not_totJumpDegree_le`:
  **Theorem 4.10** (for every $g$ with nonempty domain, there exists $f <_{\mathrm{W}} g$ with
  $\mathsf{tJ}(f) \not\le_{\mathrm{W}} g$).
- `Papers.arxiv_2402_13163.exists_weihrauchStrictLt_between_self_totJump`,
  `Papers.arxiv_2402_13163.exists_lt_between_self_totJumpDegree`:
  **Theorem 3.17** (for every $f$, there exists $h$ with $f <_{\mathrm{W}} h <_{\mathrm{W}}
  \mathsf{tJ}(f)$).
- `Papers.arxiv_2402_13163.exists_nonempty_interval_totJump_disjoint_range`,
  `Papers.arxiv_2402_13163.exists_nonempty_interval_totJumpDegree_disjoint_range`:
  **Theorem 3.18** (there exist $f <_{\mathrm{W}} g$ such that the open interval
  $(\mathsf{tJ}(f), \mathsf{tJ}(g))$ is nonempty and disjoint from $\mathrm{ran}(\mathsf{tJ})$).

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`):
  - Section 3, Theorem 3.17 (lines 988–1006): intermediate degree between $f$ and $\mathsf{tJ}(f)$.
  - Section 3, Theorem 3.18 (lines 1008–1024): non-density of $\mathrm{ran}(\mathsf{tJ})$.
  - Section 4.1, Theorem 4.10 (lines 1541–1619): absence of nontrivial $\mathsf{tJ}$-closed
    principal ideals.

## Formalization Notes

None. Note that Theorem 3.17 is proved directly under standard Lean axioms from Theorem 4.10
applied to $\mathsf{tJ}(f)$ together with join-irreducibility of $\mathsf{tJ}(f)$ (Theorem 3.15),
without needing the external upward Weihrauch density theorem cited in `jump.tex:995-996`, and
Theorem 3.18 is proved directly using the minimal cover
$\mathrm{id}|_{\mathrm{noncomputableStreams}} <_{\mathrm{W}} \mathrm{id}$ and the explicit witness
$\mathsf{tJ}(\mathrm{id}|_{\mathrm{noncomputableStreams}}) \sqcup \mathrm{LPO}$.
-/

public section

namespace Papers.arxiv_2402_13163

open Weihrauch Computability

section FiniteDomainAndScramble

private lemma exists_baire_problem_degree_eq (d : WeihrauchDegree) :
    ∃ f : Problem (ℕ → ℕ) (ℕ → ℕ), f.degree = d :=
  Quotient.inductionOn' d fun f ↦
    ⟨f, Quotient.sound (s := baireWeihrauchSetoid) (weihrauchEquiv_toBaire f).symm⟩

/-- Claim inside Theorem 4.10 (`jump.tex:1555-1563`): $\mathrm{LPO}$ is not Weihrauch reducible to
any Baire-space problem with finite domain. -/
theorem not_weihrauchReducible_lpoProblem_of_finite_dom
    {h : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hX : h.ρX = Representation.idBaire) (hY : h.ρY = Representation.idBaire)
    (hfin : h.dom.Finite) :
    ¬ WeihrauchReducible lpoProblem h := by
  classical
  intro hred
  obtain ⟨H, K, hcH, hcK, hpt⟩ := weihrauchReducible_iff_pointwise.mp hred
  let p₀ : ℕ → ℕ := fun _ ↦ 0
  have hp₀_false : false ∈ lpoProblem.toMultifunction p₀ :=
    mem_lpoProblem_toMultifunction_iff.mpr (by simp [p₀])
  obtain ⟨z₀, hz₀, u₀, hu₀, ⟨q₀, hq₀⟩, hK₀⟩ :=
    hpt (p := p₀) (x := p₀) (by simp [lpoProblem_ρX]) ⟨false, hp₀_false⟩
  have hu₀_eq : u₀ = z₀ := by simpa [hX] using hu₀
  subst u₀
  obtain ⟨r₀, hr₀, b₀, hb₀_rep, hb₀_rel⟩ :=
    hK₀ (by simp [hY] : q₀ ∈ h.ρY q₀) hq₀
  have hb₀_false : b₀ = false := by
    cases b₀
    · rfl
    · obtain ⟨t, ht⟩ := (mem_lpoProblem_toMultifunction_iff.mp hb₀_rel).mp rfl
      simp [p₀] at ht
  subst b₀
  have hr₀_0 : r₀ 0 = 0 := by
    rw [lpoProblem_ρY, Representation.mem_bool_iff] at hb₀_rep
    rcases hb₀_rep with ⟨_, h0⟩ | ⟨h1, _⟩
    · exact h0
    · cases h1
  let sepIdx (z : ℕ → ℕ) : ℕ := if hne : ∃ j : ℕ, z j ≠ z₀ j then Nat.find hne + 1 else 0
  let L₀ : ℕ := hfin.toFinset.sup sepIdx
  have hsep : ∀ z ∈ h.dom, (∀ j < L₀, z j = z₀ j) → z = z₀ := fun z hz hj ↦ by
    by_contra hne
    have hex : ∃ j : ℕ, z j ≠ z₀ j := Function.ne_iff.mp hne
    have hlt : Nat.find hex < L₀ := by
      have hle : sepIdx z ≤ L₀ := Finset.le_sup (hfin.mem_toFinset.mpr hz)
      dsimp only [sepIdx] at hle
      rw [dite_eq_left_of_eq_true (eq_true hex)] at hle
      omega
    exact Nat.find_spec hex (hj (Nat.find hex) hlt)
  obtain ⟨M₁, hM₁⟩ := hcH.isType2Continuous.exists_cylinder_eq_of_mem hz₀ L₀
  obtain ⟨M₂, hM₂⟩ := hcK.isType2Continuous.exists_cylinder_eq_of_mem hr₀ 1
  let M := max M₁ M₂
  let p₁ : ℕ → ℕ := fun k ↦ if k < M then 0 else 1
  have hp₁_cyl : p₁ ∈ PiNat.cylinder p₀ M₁ := PiNat.mem_cylinder_iff.mpr fun i hi ↦ by
    have hiM : i < M := hi.trans_le (le_max_left M₁ M₂)
    simp [p₁, p₀, hiM]
  have hpq_cyl : pairStream p₁ q₀ ∈ PiNat.cylinder (pairStream p₀ q₀) M₂ :=
    PiNat.mem_cylinder_iff.mpr fun j hj ↦ by
      rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
      · obtain ⟨d, rfl⟩ : ∃ d, j = 2 * d := ⟨j / 2, by omega⟩
        have hdM : d < M := by have := le_max_right M₁ M₂; omega
        simp [pairStream_two_mul, p₁, p₀, hdM]
      · obtain ⟨d, rfl⟩ : ∃ d, j = 2 * d + 1 := ⟨j / 2, by omega⟩
        simp [pairStream_two_mul_add_one]
  have hp₁_true : true ∈ lpoProblem.toMultifunction p₁ :=
    mem_lpoProblem_toMultifunction_iff.mpr ⟨fun _ ↦ ⟨M, by simp [p₁]⟩, fun _ ↦ rfl⟩
  obtain ⟨z₁, hz₁, u₁, hu₁, ⟨q₁, hq₁⟩, hK₁⟩ :=
    hpt (p := p₁) (x := p₁) (by simp [lpoProblem_ρX]) ⟨true, hp₁_true⟩
  have hu₁_eq : u₁ = z₁ := by simpa [hX] using hu₁
  subst u₁
  have hz₁_dom : z₁ ∈ h.dom := ⟨q₁, hq₁⟩
  have hz₁_eq : z₁ = z₀ := hsep z₁ hz₁_dom fun j hj ↦ hM₁ p₁ hp₁_cyl z₁ hz₁ j hj
  subst z₁
  obtain ⟨r₁, hr₁, b₁, hb₁_rep, hb₁_rel⟩ :=
    hK₁ (by simp [hY] : q₀ ∈ h.ρY q₀) hq₀
  have hb₁_true : b₁ = true :=
    (mem_lpoProblem_toMultifunction_iff.mp hb₁_rel).mpr ⟨M, by simp [p₁]⟩
  subst b₁
  have hr₁_0 : r₁ 0 = 1 := by
    rw [lpoProblem_ρY, Representation.mem_bool_iff] at hb₁_rep
    rcases hb₁_rep with ⟨h0, _⟩ | ⟨_, h1⟩
    · cases h0
    · exact h1
  have hr₁_eq0 : r₁ 0 = r₀ 0 := hM₂ (pairStream p₁ q₀) hpq_cyl r₁ hr₁ 0 Nat.zero_lt_one
  omega

/-- Scrambling problem $f_\xi$ (`jump.tex:1568-1571`): encodes $(x, n)$ as `prependTag n x`,
with domain $\{u \mid \xi(\mathrm{tail}(u)) = \mathrm{some}(u(0)) \wedge \mathrm{tail}(u) \in
\mathrm{dom}(g)\}$ and values $g(\mathrm{tail}(u))$. -/
def scrambleProblem (g : Problem (ℕ → ℕ) (ℕ → ℕ)) (ξ : (ℕ → ℕ) → Option ℕ) :
    Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun u ↦
    {q : ℕ → ℕ | ξ (tailStream u) = some (u 0) ∧ q ∈ g.toMultifunction (tailStream u)}⟩

/-- Input representation of `scrambleProblem g ξ`. -/
@[simp, grind =] theorem scrambleProblem_ρX (g : Problem (ℕ → ℕ) (ℕ → ℕ))
    (ξ : (ℕ → ℕ) → Option ℕ) : (scrambleProblem g ξ).ρX = Representation.idBaire :=
  ofBaireMulti_ρX _

/-- Output representation of `scrambleProblem g ξ`. -/
@[simp, grind =] theorem scrambleProblem_ρY (g : Problem (ℕ → ℕ) (ℕ → ℕ))
    (ξ : (ℕ → ℕ) → Option ℕ) : (scrambleProblem g ξ).ρY = Representation.idBaire :=
  ofBaireMulti_ρY _

/-- Baire reflection fixes `scrambleProblem g ξ`. -/
@[simp, grind =] theorem toBaire_scrambleProblem (g : Problem (ℕ → ℕ) (ℕ → ℕ))
    (ξ : (ℕ → ℕ) → Option ℕ) : (scrambleProblem g ξ).toBaire = scrambleProblem g ξ :=
  toBaire_ofBaireMulti _

/-- Membership characterization for `(scrambleProblem g ξ).toMultifunction`. -/
@[simp, grind =] theorem mem_scrambleProblem_toMultifunction_iff
    {g : Problem (ℕ → ℕ) (ℕ → ℕ)} {ξ : (ℕ → ℕ) → Option ℕ} {u q : ℕ → ℕ} :
    q ∈ (scrambleProblem g ξ).toMultifunction u ↔
      ξ (tailStream u) = some (u 0) ∧ q ∈ g.toMultifunction (tailStream u) := by
  simp [scrambleProblem]

/-- Domain characterization for `scrambleProblem g ξ`. -/
theorem mem_scrambleProblem_dom_iff {g : Problem (ℕ → ℕ) (ℕ → ℕ)}
    {ξ : (ℕ → ℕ) → Option ℕ} {u : ℕ → ℕ} :
    u ∈ (scrambleProblem g ξ).dom ↔
      ξ (tailStream u) = some (u 0) ∧ tailStream u ∈ g.dom := by
  simp only [Problem.dom_eq, Multifunction.mem_dom_iff, Set.nonempty_def,
    mem_scrambleProblem_toMultifunction_iff]
  exact ⟨fun ⟨q, hξ, hq⟩ ↦ ⟨hξ, q, hq⟩, fun ⟨hξ, q, hq⟩ ↦ ⟨q, hξ, hq⟩⟩

/-- For every scrambling map `ξ`, `scrambleProblem g ξ ≤_sW g` when `g` has `idBaire`
representations (`jump.tex:1570-1571`). -/
theorem strongWeihrauchReducible_scrambleProblem {g : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hgX : g.ρX = Representation.idBaire) (hgY : g.ρY = Representation.idBaire)
    (ξ : (ℕ → ℕ) → Option ℕ) :
    StrongWeihrauchReducible (scrambleProblem g ξ) g := by
  refine (strongWeihrauchReducible_baire_iff (scrambleProblem_ρX g ξ) (scrambleProblem_ρY g ξ)
    hgX hgY).mpr ⟨fun u ↦ Part.some (tailStream u), PFun.id (ℕ → ℕ),
      isType2Computable_tailStream, IsType2Computable.id, fun u hu ↦ ?_⟩
  obtain ⟨hξ, hdom⟩ := mem_scrambleProblem_dom_iff.mp hu
  exact ⟨tailStream u, Part.mem_some _, hdom, fun q hq ↦
    ⟨q, Part.mem_some q, mem_scrambleProblem_toMultifunction_iff.mpr ⟨hξ, hq⟩⟩⟩

/-- If `c : (ℕ → ℕ) → ℕ` has a Type-2 computable graph tagger `x ↦ prependTag (c x) x`, then
`scrambleProblem g (fun x ↦ some (c x)) ≡_sW g` (`jump.tex:1601-1603`). -/
theorem strongWeihrauchEquiv_scrambleProblem_some {g : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hgX : g.ρX = Representation.idBaire) (hgY : g.ρY = Representation.idBaire)
    {c : (ℕ → ℕ) → ℕ} (hc : IsType2Computable (fun x ↦ Part.some (prependTag (c x) x))) :
    StrongWeihrauchEquiv (scrambleProblem g (fun x ↦ some (c x))) g := by
  refine ⟨strongWeihrauchReducible_scrambleProblem hgX hgY _, ?_⟩
  refine (strongWeihrauchReducible_baire_iff hgX hgY
    (scrambleProblem_ρX g _) (scrambleProblem_ρY g _)).mpr
    ⟨fun x ↦ Part.some (prependTag (c x) x), PFun.id (ℕ → ℕ), hc, IsType2Computable.id,
      fun x hx ↦ ⟨prependTag (c x) x, Part.mem_some _, ?_, fun q hq ↦ ⟨q, Part.mem_some q, ?_⟩⟩⟩
  · rw [mem_scrambleProblem_dom_iff]
    exact ⟨by simp, by simpa using hx⟩
  · obtain ⟨_, hqg⟩ := mem_scrambleProblem_toMultifunction_iff.mp hq
    simpa using hqg

end FiniteDomainAndScramble

section FinMapStageConstruction

private noncomputable def evalFinMap : List ((ℕ → ℕ) × ℕ) → (ℕ → ℕ) → Option ℕ
  | [], _ => none
  | (z, n) :: rest, x => by
      classical
      exact if x = z then some n else evalFinMap rest x

private lemma evalFinMap_append (L₁ L₂ : List ((ℕ → ℕ) × ℕ)) (x : ℕ → ℕ) :
    evalFinMap (L₁ ++ L₂) x = (evalFinMap L₁ x).or (evalFinMap L₂ x) := by
  classical
  induction L₁ with
  | nil => rfl
  | cons zn rest ih =>
    rcases zn with ⟨z, n⟩
    dsimp only [List.cons_append, evalFinMap]
    by_cases hxz : x = z
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hxz), ite_eq_left_of_eq_true _ _ (eq_true hxz)]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hxz),
        ite_eq_right_of_eq_false _ _ (eq_false hxz), ih]

private lemma evalFinMap_append_of_eq_some {L₁ : List ((ℕ → ℕ) × ℕ)} (L₂ : List ((ℕ → ℕ) × ℕ))
    {x : ℕ → ℕ} {n : ℕ} (h : evalFinMap L₁ x = some n) :
    evalFinMap (L₁ ++ L₂) x = some n := by
  rw [evalFinMap_append, h]; rfl

private lemma evalFinMap_append_singleton_of_eq_none {L : List ((ℕ → ℕ) × ℕ)} {x : ℕ → ℕ}
    (h : evalFinMap L x = none) (n : ℕ) :
    evalFinMap (L ++ [(x, n)]) x = some n := by
  classical
  rw [evalFinMap_append, h]
  dsimp only [Option.or, evalFinMap]
  exact ite_eq_left_of_eq_true _ _ (eq_true rfl)

private lemma mem_of_evalFinMap_eq_some {L : List ((ℕ → ℕ) × ℕ)} {x : ℕ → ℕ} {n : ℕ}
    (h : evalFinMap L x = some n) : (x, n) ∈ L := by
  classical
  induction L with
  | nil => simp [evalFinMap] at h
  | cons zn rest ih =>
    rcases zn with ⟨z, m⟩
    dsimp only [evalFinMap] at h
    by_cases hxz : x = z
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hxz)] at h
      obtain rfl : m = n := Option.some.inj h
      subst x; exact List.mem_cons_self
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hxz)] at h
      exact List.mem_cons_of_mem _ (ih h)

private lemma finite_dom_scrambleProblem_evalFinMap (g : Problem (ℕ → ℕ) (ℕ → ℕ))
    (L : List ((ℕ → ℕ) × ℕ)) :
    (scrambleProblem g (evalFinMap L)).dom.Finite := by
  classical
  refine ((L.map fun zn : (ℕ → ℕ) × ℕ ↦ prependTag zn.2 zn.1).toFinset.finite_toSet).subset
    fun u hu ↦ ?_
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
  exact ⟨(tailStream u, u 0), mem_of_evalFinMap_eq_some (mem_scrambleProblem_dom_iff.mp hu).1,
    by ext (_ | k) <;> simp⟩

private def lookWord : List (List ℕ × ℕ) → List ℕ → ℕ
  | [], _ => 0
  | (w, n) :: rest, v => if v = w then n else lookWord rest v

private lemma computable_lookWord : ∀ tbl : List (List ℕ × ℕ), Computable (lookWord tbl)
  | [] => Computable.const 0
  | (w, n) :: rest =>
    computable_ite_prop
      ((Primrec.eq (α := List ℕ)).decide.to_comp.comp Computable.id (Computable.const w))
      (Computable.const n) (computable_lookWord rest)

private lemma prefixWord_eq_of_le {u v : ℕ → ℕ} {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    (heq : prefixWord u K₂ = prefixWord v K₂) : prefixWord u K₁ = prefixWord v K₁ := by
  have h1 : (prefixWord u K₂).take K₁ = prefixWord u K₁ := by
    have hp : prefixWord u K₁ <+: prefixWord u K₂ := prefixWord_isPrefix_iff.mpr hK
    rw [List.prefix_iff_eq_take, length_prefixWord] at hp; exact hp.symm
  have h2 : (prefixWord v K₂).take K₁ = prefixWord v K₁ := by
    have hp : prefixWord v K₁ <+: prefixWord v K₂ := prefixWord_isPrefix_iff.mpr hK
    rw [List.prefix_iff_eq_take, length_prefixWord] at hp; exact hp.symm
  rw [← h1, ← h2, heq]

private lemma exists_sep_stream (x : ℕ → ℕ) :
    ∀ L : List ((ℕ → ℕ) × ℕ), ∃ K : ℕ, ∀ b ∈ L, prefixWord x K = prefixWord b.1 K → x = b.1
  | [] => ⟨0, by simp⟩
  | b :: rest => by
    classical
    obtain ⟨K₁, hK₁⟩ := exists_sep_stream x rest
    by_cases hxb : x = b.1
    · refine ⟨K₁, fun y hy hpfx ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact hxb
      · exact hK₁ y hmem hpfx
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hxb
      let K := max K₁ (j + 1)
      refine ⟨K, fun y hy hpfx ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hmem
      · have hjK : j < K := lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right K₁ (j + 1))
        have heq_j : x j = y.1 j := by
          have hget := congrArg (fun w : List ℕ ↦ w.getD j 0) hpfx
          rw [getD_prefixWord _ hjK 0, getD_prefixWord _ hjK 0] at hget
          exact hget
        exact (hj heq_j).elim
      · exact hK₁ y hmem (prefixWord_eq_of_le (le_max_left K₁ (j + 1)) hpfx)

private lemma exists_sep_len :
    ∀ L : List ((ℕ → ℕ) × ℕ), ∃ K : ℕ,
      ∀ a ∈ L, ∀ b ∈ L, prefixWord a.1 K = prefixWord b.1 K → a.1 = b.1
  | [] => ⟨0, by simp⟩
  | a :: rest => by
    obtain ⟨K₁, hK₁⟩ := exists_sep_len rest
    obtain ⟨K₂, hK₂⟩ := exists_sep_stream a.1 rest
    let K := max K₁ K₂
    refine ⟨K, fun u hu v hv hpfx ↦ ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu_rest
    · rcases List.mem_cons.mp hv with rfl | hv_rest
      · rfl
      · exact hK₂ v hv_rest (prefixWord_eq_of_le (le_max_right K₁ K₂) hpfx)
    · rcases List.mem_cons.mp hv with rfl | hv_rest
      · exact (hK₂ u hu_rest (prefixWord_eq_of_le (le_max_right K₁ K₂) hpfx.symm)).symm
      · exact hK₁ u hu_rest v hv_rest (prefixWord_eq_of_le (le_max_left K₁ K₂) hpfx)

private lemma exists_computable_ext_evalFinMap (L : List ((ℕ → ℕ) × ℕ)) :
    ∃ c : (ℕ → ℕ) → ℕ,
      (∀ x n, evalFinMap L x = some n → c x = n) ∧
      IsType2Computable (fun x ↦ Part.some (prependTag (c x) x)) := by
  classical
  obtain ⟨K, hK⟩ := exists_sep_len L
  let tbl : List (List ℕ × ℕ) := L.map fun zn ↦ (prefixWord zn.1 K, zn.2)
  let c (x : ℕ → ℕ) : ℕ := lookWord tbl (prefixWord x K)
  have hc_ext : ∀ x n, evalFinMap L x = some n → c x = n := fun x n hx ↦ by
    have hx_mem : (x, n) ∈ L := mem_of_evalFinMap_eq_some hx
    suffices ∀ M : List ((ℕ → ℕ) × ℕ), (∀ b ∈ M, b ∈ L) →
        evalFinMap M x = some n →
        lookWord (M.map fun zn ↦ (prefixWord zn.1 K, zn.2)) (prefixWord x K) = n from
      this L (fun _ hb ↦ hb) hx
    intro M hsub hM
    induction M with
    | nil => simp [evalFinMap] at hM
    | cons zn rest ih =>
      rcases zn with ⟨z, m⟩
      dsimp only [evalFinMap] at hM
      dsimp only [List.map, lookWord]
      by_cases hxz : x = z
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hxz)] at hM
        obtain rfl : m = n := Option.some.inj hM
        subst x
        exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hxz)] at hM
        have hne_w : prefixWord x K ≠ prefixWord z K := fun hw ↦
          hxz (hK (x, n) hx_mem (z, m) (hsub (z, m) List.mem_cons_self) hw)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne_w)]
        exact ih (fun b hb ↦ hsub b (List.mem_cons_of_mem _ hb)) hM
  let bound (m : ℕ) : ℕ := max K m
  have hbound : Computable bound :=
    Primrec.nat_max.to_comp.comp (Computable.const K) Computable.id
  let gStep (w : List ℕ) (m : ℕ) : ℕ :=
    if m = 0 then lookWord tbl (w.take K) else w.getD (m - 1) 0
  have hgStep : Computable₂ gStep :=
    (computable_ite_prop
      ((Primrec.eq (α := ℕ)).decide.to_comp.comp Computable.snd (Computable.const 0))
      ((computable_lookWord tbl).comp (computable_list_take.comp (Computable.const K)
        Computable.fst))
      (computable_list_getD0.comp Computable.fst (Computable.pred.comp Computable.snd))).to₂
  refine ⟨c, hc_ext, isType2Computable_bounded hbound hgStep fun x m ↦ ?_⟩
  rcases m with _ | d
  · dsimp only [gStep, bound]
    simp only [↓reduceIte, prependTag_zero]
    have htake : (prefixWord x (max K 0)).take K = prefixWord x K := by
      have hp : prefixWord x K <+: prefixWord x (max K 0) :=
        prefixWord_isPrefix_iff.mpr (le_max_left K 0)
      rw [List.prefix_iff_eq_take, length_prefixWord] at hp; exact hp.symm
    rw [htake]
  · dsimp only [gStep, bound]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, prependTag_succ]
    exact (getD_prefixWord x
      (lt_of_lt_of_le (Nat.lt_succ_self d) (le_max_right K (d + 1))) 0).symm.symm

private lemma exists_even_fail {g : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hgX : g.ρX = Representation.idBaire) (hgY : g.ρY = Representation.idBaire)
    (hnofin : ∀ h : Problem (ℕ → ℕ) (ℕ → ℕ),
      h.ρX = Representation.idBaire → h.ρY = Representation.idBaire →
      h.dom.Finite → ¬ WeihrauchEquiv g h)
    (L : List ((ℕ → ℕ) × ℕ)) (e i : ℕ) :
    ∃ x ∈ g.dom, ∀ u ∈ evalType2 e x, u ∈ (scrambleProblem g (evalFinMap L)).dom →
      ∃ q ∈ (scrambleProblem g (evalFinMap L)).toMultifunction u,
        ∀ r ∈ evalType2 i (pairStream x q), r ∉ g.toMultifunction x := by
  by_contra hno
  push Not at hno
  have hred : WeihrauchReducible g (scrambleProblem g (evalFinMap L)) :=
    (weihrauchReducible_baire_iff hgX hgY
      (scrambleProblem_ρX g _) (scrambleProblem_ρY g _)).mpr
      ⟨evalType2 e, evalType2 i, isType2Computable_evalType2 e, isType2Computable_evalType2 i, hno⟩
  exact hnofin (scrambleProblem g (evalFinMap L))
    (scrambleProblem_ρX g _) (scrambleProblem_ρY g _)
    (finite_dom_scrambleProblem_evalFinMap g L)
    ⟨hred, (strongWeihrauchReducible_scrambleProblem hgX hgY _).weihrauchReducible⟩

private lemma exists_odd_fail {g : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hgX : g.ρX = Representation.idBaire) (hgY : g.ρY = Representation.idBaire)
    {c : (ℕ → ℕ) → ℕ} (hc : IsType2Computable (fun x ↦ Part.some (prependTag (c x) x)))
    (e i : ℕ) :
    ∃ w : ℕ → ℕ, ∀ y ∈ evalType2 e w, y ∈ g.dom →
      ∃ q ∈ g.toMultifunction y,
        ∀ t ∈ evalType2 i (pairStream w q),
          t ∉ (totJump (scrambleProblem g (fun z ↦ some (c z)))).toMultifunction w := by
  by_contra hno
  push Not at hno
  let ftilde := scrambleProblem g (fun z ↦ some (c z))
  have hred : WeihrauchReducible (totJump ftilde) g :=
    (weihrauchReducible_baire_iff (totJump_ρX ftilde) (totJump_ρY ftilde) hgX hgY).mpr
      ⟨evalType2 e, evalType2 i, isType2Computable_evalType2 e, isType2Computable_evalType2 i,
        fun w _ ↦ hno w⟩
  have heqv_fg : WeihrauchEquiv ftilde g :=
    (strongWeihrauchEquiv_scrambleProblem_some hgX hgY hc).weihrauchEquiv
  exact (weihrauchStrictLt_totJump g).2
    ((weihrauchEquiv_totJump_of_weihrauchEquiv heqv_fg).2.trans hred)

private lemma totJump_scramble_congr_at {g : Problem (ℕ → ℕ) (ℕ → ℕ)}
    {ξ₁ ξ₂ : (ℕ → ℕ) → Option ℕ} {w u : ℕ → ℕ}
    (hu : u ∈ evalType2 (w 0) (tailStream (tailStream w)))
    (hξ : ξ₁ (tailStream u) = ξ₂ (tailStream u)) :
    (totJump (scrambleProblem g ξ₁)).toMultifunction w =
      (totJump (scrambleProblem g ξ₂)).toMultifunction w := by
  have hmf : (scrambleProblem g ξ₁).toMultifunction u =
      (scrambleProblem g ξ₂).toMultifunction u := by
    ext r; simp [mem_scrambleProblem_toMultifunction_iff, hξ]
  have hdom_u : u ∈ (scrambleProblem g ξ₁).dom ↔ u ∈ (scrambleProblem g ξ₂).dom := by
    rw [mem_scrambleProblem_dom_iff, mem_scrambleProblem_dom_iff, hξ]
  have hval_iff : totJumpValid (scrambleProblem g ξ₁) (w 0) (w 1) (tailStream (tailStream w)) ↔
      totJumpValid (scrambleProblem g ξ₂) (w 0) (w 1) (tailStream (tailStream w)) := by
    simp only [totJumpValid_iff, toBaire_scrambleProblem]
    refine and_congr ?_ (forall_congr' fun r ↦ imp_congr_right fun hr ↦ ?_)
    · refine ⟨fun ⟨r, hr, hrd⟩ ↦ ?_, fun ⟨r, hr, hrd⟩ ↦ ?_⟩
      · obtain rfl : r = u := Part.mem_unique hr hu
        exact ⟨r, hr, hdom_u.mp hrd⟩
      · obtain rfl : r = u := Part.mem_unique hr hu
        exact ⟨r, hr, hdom_u.mpr hrd⟩
    · obtain rfl : r = u := Part.mem_unique hr hu
      rw [hmf]
  ext t
  simp only [mem_totJump_toMultifunction_iff, toBaire_scrambleProblem, hval_iff]
  refine imp_congr_right fun _ ↦ exists_congr fun r ↦ and_congr_right fun hr ↦ ?_
  obtain rfl : r = u := Part.mem_unique hr hu
  rw [hmf]

private lemma exists_scramble_witness_of_not_finite_dom {g : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hgX : g.ρX = Representation.idBaire) (hgY : g.ρY = Representation.idBaire)
    (hnofin : ∀ h : Problem (ℕ → ℕ) (ℕ → ℕ),
      h.ρX = Representation.idBaire → h.ρY = Representation.idBaire →
      h.dom.Finite → ¬ WeihrauchEquiv g h) :
    ∃ ξ : (ℕ → ℕ) → Option ℕ,
      WeihrauchStrictLt (scrambleProblem g ξ) g ∧
      ¬ WeihrauchReducible (totJump (scrambleProblem g ξ)) g := by
  classical
  let evenExtra (code : ℕ) (L : List ((ℕ → ℕ) × ℕ)) : List ((ℕ → ℕ) × ℕ) :=
    let hex := exists_even_fail hgX hgY hnofin L code.unpair.1 code.unpair.2
    if hnone : ∃ u ∈ evalType2 code.unpair.1 hex.choose, evalFinMap L (tailStream u) = none then
      [(tailStream hnone.choose, hnone.choose 0 + 1)]
    else []
  let oddExtra (code : ℕ) (L : List ((ℕ → ℕ) × ℕ)) : List ((ℕ → ℕ) × ℕ) :=
    let hext := exists_computable_ext_evalFinMap L
    let c := hext.choose
    let hodd := exists_odd_fail hgX hgY hext.choose_spec.2 code.unpair.1 code.unpair.2
    let w := hodd.choose
    if hconv : ∃ y ∈ evalType2 code.unpair.1 w, y ∈ g.dom ∧
        ∀ q ∈ g.toMultifunction y, (evalType2 code.unpair.2 (pairStream w q)).Dom then
      let ftilde := scrambleProblem g (fun z ↦ some (c z))
      if hju : ∃ u ∈ evalType2 (w 0) (tailStream (tailStream w)), u ∈ ftilde.dom then
        [(tailStream hju.choose, hju.choose 0)]
      else []
    else []
  let extraStep (s : ℕ) (L : List ((ℕ → ℕ) × ℕ)) : List ((ℕ → ℕ) × ℕ) :=
    if s % 2 = 0 then evenExtra (s / 2) L else oddExtra (s / 2) L
  let ξSeq : ℕ → List ((ℕ → ℕ) × ℕ) := Nat.rec [] fun s L ↦ L ++ extraStep s L
  have hξSeq_succ : ∀ s : ℕ, ξSeq (s + 1) = ξSeq s ++ extraStep s (ξSeq s) := fun _ ↦ rfl
  have hξSeq_even : ∀ code : ℕ,
      ξSeq (2 * code + 1) = ξSeq (2 * code) ++ evenExtra code (ξSeq (2 * code)) := fun code ↦ by
    change ξSeq (2 * code) ++ extraStep (2 * code) (ξSeq (2 * code)) = _
    dsimp only [extraStep]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : 2 * code % 2 = 0)),
      show 2 * code / 2 = code by omega]
  have hξSeq_odd : ∀ code : ℕ,
      ξSeq (2 * code + 2) = ξSeq (2 * code + 1) ++ oddExtra code (ξSeq (2 * code + 1)) :=
    fun code ↦ by
      change ξSeq (2 * code + 1) ++ extraStep (2 * code + 1) (ξSeq (2 * code + 1)) = _
      dsimp only [extraStep]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ (2 * code + 1) % 2 = 0)),
        show (2 * code + 1) / 2 = code by omega]
  have hξSeq_add : ∀ (s d : ℕ) {x : ℕ → ℕ} {n : ℕ},
      evalFinMap (ξSeq s) x = some n → evalFinMap (ξSeq (s + d)) x = some n := by
    intro s d x n hx
    induction d with
    | zero => simpa using hx
    | succ d ih =>
      rw [Nat.add_succ, hξSeq_succ]
      exact evalFinMap_append_of_eq_some _ ih
  have hξSeq_mono : ∀ {s t : ℕ}, s ≤ t → ∀ {x : ℕ → ℕ} {n : ℕ},
      evalFinMap (ξSeq s) x = some n → evalFinMap (ξSeq t) x = some n := fun hst _ _ hx ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
    exact hξSeq_add _ d hx
  let ξ (x : ℕ → ℕ) : Option ℕ :=
    if hex : ∃ s : ℕ, (evalFinMap (ξSeq s) x).isSome then
      evalFinMap (ξSeq (Nat.find hex)) x
    else none
  have hξ_eq_some_iff : ∀ (x : ℕ → ℕ) (n : ℕ),
      ξ x = some n ↔ ∃ s : ℕ, evalFinMap (ξSeq s) x = some n := fun x n ↦ by
    refine ⟨fun h ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
    · dsimp only [ξ] at h
      by_cases hex : ∃ s : ℕ, (evalFinMap (ξSeq s) x).isSome
      · rw [dite_eq_left_of_eq_true (eq_true hex)] at h
        exact ⟨Nat.find hex, h⟩
      · rw [dite_eq_right_of_eq_false (eq_false hex)] at h
        cases h
    · have hex : ∃ t : ℕ, (evalFinMap (ξSeq t) x).isSome := ⟨s, by rw [hs]; rfl⟩
      dsimp only [ξ]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
      have h1 := hξSeq_mono (le_max_left (Nat.find hex) s) hm
      have h2 := hξSeq_mono (le_max_right (Nat.find hex) s) hs
      obtain rfl : m = n := Option.some.inj (h1.symm.trans h2)
      exact hm
  refine ⟨ξ, ⟨(strongWeihrauchReducible_scrambleProblem hgX hgY ξ).weihrauchReducible, ?_⟩, ?_⟩
  · intro hgf
    obtain ⟨Φ, Ψ, hcΦ, hcΨ, hpt⟩ := (weihrauchReducible_baire_iff hgX hgY
      (scrambleProblem_ρX g ξ) (scrambleProblem_ρY g ξ)).mp hgf
    obtain ⟨e, rfl⟩ := exists_evalType2_eq hcΦ
    obtain ⟨i, rfl⟩ := exists_evalType2_eq hcΨ
    have hce1 : (Nat.pair e i).unpair.1 = e := (Nat.unpair_pair e i).symm ▸ rfl
    have hce2 : (Nat.pair e i).unpair.2 = i := (Nat.unpair_pair e i).symm ▸ rfl
    have hx_dom : (exists_even_fail hgX hgY hnofin (ξSeq (2 * Nat.pair e i))
        (Nat.pair e i).unpair.1 (Nat.pair e i).unpair.2).choose ∈ g.dom :=
      (exists_even_fail hgX hgY hnofin (ξSeq (2 * Nat.pair e i))
        (Nat.pair e i).unpair.1 (Nat.pair e i).unpair.2).choose_spec.1
    have hx_fail := (exists_even_fail hgX hgY hnofin (ξSeq (2 * Nat.pair e i))
        (Nat.pair e i).unpair.1 (Nat.pair e i).unpair.2).choose_spec.2
    obtain ⟨u, hu, hu_dom, hKu⟩ := hpt
      (exists_even_fail hgX hgY hnofin (ξSeq (2 * Nat.pair e i))
        (Nat.pair e i).unpair.1 (Nat.pair e i).unpair.2).choose hx_dom
    have hu' : u ∈ evalType2 (Nat.pair e i).unpair.1
        (exists_even_fail hgX hgY hnofin (ξSeq (2 * Nat.pair e i))
          (Nat.pair e i).unpair.1 (Nat.pair e i).unpair.2).choose :=
      (congrArg (fun a ↦ u ∈ evalType2 a _) hce1).mpr hu
    by_cases hnone : ∃ u₀ ∈ evalType2 (Nat.pair e i).unpair.1
        (exists_even_fail hgX hgY hnofin (ξSeq (2 * Nat.pair e i))
          (Nat.pair e i).unpair.1 (Nat.pair e i).unpair.2).choose,
        evalFinMap (ξSeq (2 * Nat.pair e i)) (tailStream u₀) = none
    · have hstep : ξSeq (2 * Nat.pair e i + 1) =
          ξSeq (2 * Nat.pair e i) ++ [(tailStream hnone.choose, hnone.choose 0 + 1)] := by
        rw [hξSeq_even (Nat.pair e i)]
        dsimp only [evenExtra]
        rw [dite_eq_left_of_eq_true (eq_true hnone)]
      obtain ⟨hu₀, hnone₀⟩ := hnone.choose_spec
      obtain rfl : hnone.choose = u := Part.mem_unique hu₀ hu'
      have hev_succ : evalFinMap (ξSeq (2 * Nat.pair e i + 1)) (tailStream hnone.choose) =
          some (hnone.choose 0 + 1) := by
        rw [hstep]
        exact evalFinMap_append_singleton_of_eq_none hnone₀ _
      have hξ_val : ξ (tailStream hnone.choose) = some (hnone.choose 0 + 1) :=
        (hξ_eq_some_iff _ _).mpr ⟨2 * Nat.pair e i + 1, hev_succ⟩
      have hξ_u := (mem_scrambleProblem_dom_iff.mp hu_dom).1
      rw [hξ_val] at hξ_u
      have := Option.some.inj hξ_u
      omega
    · have hnot_none : evalFinMap (ξSeq (2 * Nat.pair e i)) (tailStream u) ≠ none :=
        fun hn ↦ hnone ⟨u, hu', hn⟩
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hnot_none
      have hξ_m : ξ (tailStream u) = some m :=
        (hξ_eq_some_iff _ _).mpr ⟨2 * Nat.pair e i, hm⟩
      obtain ⟨hξ_u0, htail_dom⟩ := mem_scrambleProblem_dom_iff.mp hu_dom
      obtain rfl : m = u 0 := Option.some.inj (hξ_m.symm.trans hξ_u0)
      have hu_fs : u ∈ (scrambleProblem g (evalFinMap (ξSeq (2 * Nat.pair e i)))).dom :=
        mem_scrambleProblem_dom_iff.mpr ⟨hm, htail_dom⟩
      obtain ⟨q, hq_fs, hq_bad⟩ := hx_fail u hu' hu_fs
      have hq_f : q ∈ (scrambleProblem g ξ).toMultifunction u :=
        mem_scrambleProblem_toMultifunction_iff.mpr
          ⟨hξ_m, (mem_scrambleProblem_toMultifunction_iff.mp hq_fs).2⟩
      obtain ⟨r, hr, hrg⟩ := hKu q hq_f
      exact hq_bad r ((congrArg (fun a ↦ r ∈ evalType2 a _) hce2).mpr hr) hrg
  · intro hjg
    obtain ⟨Φ, Ψ, hcΦ, hcΨ, hpt⟩ := (weihrauchReducible_baire_iff
      (totJump_ρX _) (totJump_ρY _) hgX hgY).mp hjg
    obtain ⟨e, rfl⟩ := exists_evalType2_eq hcΦ
    obtain ⟨i, rfl⟩ := exists_evalType2_eq hcΨ
    have hce1 : (Nat.pair e i).unpair.1 = e := (Nat.unpair_pair e i).symm ▸ rfl
    have hce2 : (Nat.pair e i).unpair.2 = i := (Nat.unpair_pair e i).symm ▸ rfl
    have hc_ext : ∀ z n,
        evalFinMap (ξSeq (2 * Nat.pair e i + 1)) z = some n →
          (exists_computable_ext_evalFinMap (ξSeq (2 * Nat.pair e i + 1))).choose z = n :=
      (exists_computable_ext_evalFinMap (ξSeq (2 * Nat.pair e i + 1))).choose_spec.1
    have hw_fail := (exists_odd_fail hgX hgY
      (exists_computable_ext_evalFinMap (ξSeq (2 * Nat.pair e i + 1))).choose_spec.2
      (Nat.pair e i).unpair.1 (Nat.pair e i).unpair.2).choose_spec
    obtain ⟨y, hy, hy_dom, hKy⟩ := hpt
      (exists_odd_fail hgX hgY
        (exists_computable_ext_evalFinMap (ξSeq (2 * Nat.pair e i + 1))).choose_spec.2
        (Nat.pair e i).unpair.1 (Nat.pair e i).unpair.2).choose
      (by rw [totJump_dom]; trivial)
    have hy' : y ∈ evalType2 (Nat.pair e i).unpair.1
        (exists_odd_fail hgX hgY
          (exists_computable_ext_evalFinMap (ξSeq (2 * Nat.pair e i + 1))).choose_spec.2
          (Nat.pair e i).unpair.1 (Nat.pair e i).unpair.2).choose :=
      (congrArg (fun a ↦ y ∈ evalType2 a _) hce1).mpr hy
    have hconv : ∃ y₀ ∈ evalType2 (Nat.pair e i).unpair.1
        (exists_odd_fail hgX hgY
          (exists_computable_ext_evalFinMap (ξSeq (2 * Nat.pair e i + 1))).choose_spec.2
          (Nat.pair e i).unpair.1 (Nat.pair e i).unpair.2).choose,
        y₀ ∈ g.dom ∧ ∀ q ∈ g.toMultifunction y₀,
          (evalType2 (Nat.pair e i).unpair.2 (pairStream
            (exists_odd_fail hgX hgY
              (exists_computable_ext_evalFinMap (ξSeq (2 * Nat.pair e i + 1))).choose_spec.2
              (Nat.pair e i).unpair.1 (Nat.pair e i).unpair.2).choose q)).Dom :=
      ⟨y, hy', hy_dom, fun q hq ↦ by
        obtain ⟨t, ht, _⟩ := hKy q hq
        exact Part.dom_iff_mem.mpr ⟨t, (congrArg (fun a ↦ t ∈ evalType2 a _) hce2).mpr ht⟩⟩
    obtain ⟨q₀, hq₀, hq₀_bad⟩ := hw_fail y hy' hy_dom
    obtain ⟨t₀, ht₀, ht₀_mem⟩ := hKy q₀ hq₀
    have ht₀' : t₀ ∈ evalType2 (Nat.pair e i).unpair.2 (pairStream
        (exists_odd_fail hgX hgY
          (exists_computable_ext_evalFinMap (ξSeq (2 * Nat.pair e i + 1))).choose_spec.2
          (Nat.pair e i).unpair.1 (Nat.pair e i).unpair.2).choose q₀) :=
      (congrArg (fun a ↦ t₀ ∈ evalType2 a _) hce2).mpr ht₀
    have ht₀_not := hq₀_bad t₀ ht₀'
    have hval_tilde : totJumpValid (scrambleProblem g fun z ↦
        some ((exists_computable_ext_evalFinMap (ξSeq (2 * Nat.pair e i + 1))).choose z))
        ((exists_odd_fail hgX hgY
          (exists_computable_ext_evalFinMap (ξSeq (2 * Nat.pair e i + 1))).choose_spec.2
          (Nat.pair e i).unpair.1 (Nat.pair e i).unpair.2).choose 0)
        ((exists_odd_fail hgX hgY
          (exists_computable_ext_evalFinMap (ξSeq (2 * Nat.pair e i + 1))).choose_spec.2
          (Nat.pair e i).unpair.1 (Nat.pair e i).unpair.2).choose 1)
        (tailStream (tailStream
          (exists_odd_fail hgX hgY
            (exists_computable_ext_evalFinMap (ξSeq (2 * Nat.pair e i + 1))).choose_spec.2
            (Nat.pair e i).unpair.1 (Nat.pair e i).unpair.2).choose)) := by
      by_contra hnv
      exact ht₀_not (mem_totJump_toMultifunction_iff.mpr fun hv ↦ (hnv hv).elim)
    have hju : ∃ u ∈ evalType2 ((exists_odd_fail hgX hgY
          (exists_computable_ext_evalFinMap (ξSeq (2 * Nat.pair e i + 1))).choose_spec.2
          (Nat.pair e i).unpair.1 (Nat.pair e i).unpair.2).choose 0)
        (tailStream (tailStream
          (exists_odd_fail hgX hgY
            (exists_computable_ext_evalFinMap (ξSeq (2 * Nat.pair e i + 1))).choose_spec.2
            (Nat.pair e i).unpair.1 (Nat.pair e i).unpair.2).choose)),
        u ∈ (scrambleProblem g fun z ↦
          some ((exists_computable_ext_evalFinMap
            (ξSeq (2 * Nat.pair e i + 1))).choose z)).dom := by
      obtain ⟨⟨u, hu, hud⟩, _⟩ := totJumpValid_iff.mp hval_tilde
      exact ⟨u, hu, by simpa using hud⟩
    have hstep : ξSeq (2 * Nat.pair e i + 2) =
        ξSeq (2 * Nat.pair e i + 1) ++ [(tailStream hju.choose, hju.choose 0)] := by
      rw [hξSeq_odd (Nat.pair e i)]
      dsimp only [oddExtra]
      rw [dite_eq_left_of_eq_true (eq_true hconv), dite_eq_left_of_eq_true (eq_true hju)]
    obtain ⟨hu_ev, hu_dom⟩ := hju.choose_spec
    have hcu : (exists_computable_ext_evalFinMap (ξSeq (2 * Nat.pair e i + 1))).choose
        (tailStream hju.choose) = hju.choose 0 :=
      Option.some.inj (mem_scrambleProblem_dom_iff.mp hu_dom).1
    have hev_succ : evalFinMap (ξSeq (2 * Nat.pair e i + 2)) (tailStream hju.choose) =
        some (hju.choose 0) := by
      cases hcur : evalFinMap (ξSeq (2 * Nat.pair e i + 1)) (tailStream hju.choose) with
      | none =>
        rw [hstep]
        exact evalFinMap_append_singleton_of_eq_none hcur _
      | some m =>
        have hmc := hc_ext _ m hcur
        obtain rfl : m = hju.choose 0 := hmc.symm.trans hcu
        rw [hstep]
        exact evalFinMap_append_of_eq_some _ hcur
    have hξ_u : ξ (tailStream hju.choose) =
        some ((exists_computable_ext_evalFinMap (ξSeq (2 * Nat.pair e i + 1))).choose
          (tailStream hju.choose)) := by
      rw [hcu]
      exact (hξ_eq_some_iff _ _).mpr ⟨2 * Nat.pair e i + 2, hev_succ⟩
    have hcongr := totJump_scramble_congr_at (g := g) (ξ₁ := ξ)
      (ξ₂ := fun z ↦
        some ((exists_computable_ext_evalFinMap (ξSeq (2 * Nat.pair e i + 1))).choose z))
      hu_ev hξ_u
    rw [hcongr] at ht₀_mem
    exact ht₀_not ht₀_mem

/-- **Theorem 4.10** (`jump.tex:1541-1619`): for every computational problem $g$ with nonempty
domain, there exists a Baire-space problem $f <_{\mathrm{W}} g$ such that
$\mathsf{tJ}(f) \not\le_{\mathrm{W}} g$ (no nonempty principal Weihrauch ideal is closed under
$\mathsf{tJ}$). -/
theorem exists_weihrauchStrictLt_and_not_weihrauchReducible_totJump
    {X Y : Type*} (g : Problem X Y) (hg : g.dom.Nonempty) :
    ∃ f : Problem (ℕ → ℕ) (ℕ → ℕ),
      f.ρX = Representation.idBaire ∧ f.ρY = Representation.idBaire ∧
      WeihrauchStrictLt f g ∧ ¬ WeihrauchReducible (totJump f) g := by
  classical
  let g' : Problem (ℕ → ℕ) (ℕ → ℕ) := g.toBaire
  have hg'X : g'.ρX = Representation.idBaire := Problem.toBaire_ρX g
  have hg'Y : g'.ρY = Representation.idBaire := Problem.toBaire_ρY g
  have heqv_g : WeihrauchEquiv g' g := (weihrauchEquiv_toBaire g).symm
  obtain ⟨x₀, hx₀⟩ := hg
  obtain ⟨p₀, hp₀⟩ := g.ρX.exists_mem x₀
  have hg'_ne : g'.dom.Nonempty := by
    rw [toBaire_dom]
    exact ⟨p₀, (Problem.mem_realizerDom_iff g).mpr ⟨x₀, hp₀, hx₀⟩⟩
  suffices ∃ f : Problem (ℕ → ℕ) (ℕ → ℕ),
      f.ρX = Representation.idBaire ∧ f.ρY = Representation.idBaire ∧
      WeihrauchStrictLt f g' ∧ ¬ WeihrauchReducible (totJump f) g' by
    obtain ⟨f, hfX, hfY, hlt, hnot⟩ := this
    exact ⟨f, hfX, hfY,
      ⟨hlt.1.trans heqv_g.1, fun hgf ↦ hlt.2 (heqv_g.1.trans hgf)⟩,
      fun hjg ↦ hnot (hjg.trans heqv_g.2)⟩
  by_cases hid_le : WeihrauchReducible Problem.idBaire g'
  · by_cases hg'_le_id : WeihrauchReducible g' Problem.idBaire
    · let f := restrictDom Problem.idBaire noncomputableStreams
      have hlt_id := weihrauchStrictLt_restrictDom_noncomputableStreams_idBaire
      refine ⟨f, by simp [f], by simp [f],
        ⟨hlt_id.1.trans hid_le, fun hfg ↦ hlt_id.2 (hid_le.trans hfg)⟩,
        fun hjf ↦ ?_⟩
      have hf_empty : f.dom = ∅ :=
        weihrauchReducible_totJump_idBaire_iff.mp (hjf.trans hg'_le_id)
      exact weihrauchStrictLt_emptyProblem_restrictDom_noncomputableStreams.2
        (weihrauchReducible_emptyProblem_iff.mpr hf_empty)
    · have hid_lt : WeihrauchStrictLt Problem.idBaire g' := ⟨hid_le, hg'_le_id⟩
      by_cases hfin : ∃ h : Problem (ℕ → ℕ) (ℕ → ℕ),
          h.ρX = Representation.idBaire ∧ h.ρY = Representation.idBaire ∧
          h.dom.Finite ∧ WeihrauchEquiv g' h
      · obtain ⟨h, hhX, hhY, hhfin, heqv_h⟩ := hfin
        refine ⟨Problem.idBaire, Problem.idBaire_ρX, Problem.idBaire_ρY, hid_lt, fun hjid ↦ ?_⟩
        exact not_weihrauchReducible_lpoProblem_of_finite_dom hhX hhY hhfin
          (weihrauchStrictLt_lpoProblem_totJump_idBaire.1.trans (hjid.trans heqv_h.1))
      · push Not at hfin
        obtain ⟨ξ, hlt_ξ, hnot_ξ⟩ := exists_scramble_witness_of_not_finite_dom hg'X hg'Y hfin
        exact ⟨scrambleProblem g' ξ, scrambleProblem_ρX g' ξ, scrambleProblem_ρY g' ξ,
          hlt_ξ, hnot_ξ⟩
  · refine ⟨emptyProblem, emptyProblem_ρX, emptyProblem_ρY,
      ⟨weihrauchReducible_emptyProblem g', fun hge ↦ ?_⟩, fun hje ↦ ?_⟩
    · have hempty : g'.dom = ∅ := weihrauchReducible_emptyProblem_iff.mp hge
      obtain ⟨q, hq⟩ := hg'_ne
      rw [hempty] at hq
      exact hq
    · exact hid_le (weihrauchEquiv_totJump_emptyProblem.2.trans hje)

/-- **Theorem 4.10** (degree form): for every nonzero Weihrauch degree $d \neq \perp$, there exists
$c < d$ such that $\mathsf{tJ}(c) \not\le d$. -/
theorem exists_lt_and_not_totJumpDegree_le {d : WeihrauchDegree} (hd : d ≠ ⊥) :
    ∃ c : WeihrauchDegree, c < d ∧ ¬ totJumpDegree c ≤ d := by
  obtain ⟨g, rfl⟩ := exists_baire_problem_degree_eq d
  have hg_ne : g.dom.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun he ↦ hd (degree_eq_bot_iff.mpr he)
  obtain ⟨f, _, _, hlt, hnot⟩ := exists_weihrauchStrictLt_and_not_weihrauchReducible_totJump g hg_ne
  refine ⟨f.degree, Problem.degree_lt_degree_iff.mpr hlt, ?_⟩
  rw [totJumpDegree_degree, Problem.degree_le_degree_iff]
  exact hnot

end FinMapStageConstruction

section IntermediateAndNonDenseRange

/-- **Theorem 3.17** (`jump.tex:988-1006`): for every computational problem $f$, there exists a
Baire-space problem $h$ such that $f <_{\mathrm{W}} h <_{\mathrm{W}} \mathsf{tJ}(f)$. -/
theorem exists_weihrauchStrictLt_between_self_totJump {X Y : Type*} (f : Problem X Y) :
    ∃ h : Problem (ℕ → ℕ) (ℕ → ℕ),
      h.ρX = Representation.idBaire ∧ h.ρY = Representation.idBaire ∧
      WeihrauchStrictLt f h ∧ WeihrauchStrictLt h (totJump f) := by
  have hne : (totJump f).dom.Nonempty := ⟨fun _ ↦ 0, by rw [totJump_dom]; trivial⟩
  obtain ⟨h₀, _, _, hh₀_lt, hh₀_not⟩ :=
    exists_weihrauchStrictLt_and_not_weihrauchReducible_totJump (totJump f) hne
  let h : Problem (ℕ → ℕ) (ℕ → ℕ) := (f.toBaire.coprod h₀).toBaire
  have heqv_cop : WeihrauchEquiv h (f.toBaire.coprod h₀) := (weihrauchEquiv_toBaire _).symm
  have heqv_f : WeihrauchEquiv f.toBaire f := (weihrauchEquiv_toBaire f).symm
  refine ⟨h, Problem.toBaire_ρX _, Problem.toBaire_ρY _, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact heqv_f.2.trans ((weihrauchReducible_coprod_left f.toBaire h₀).trans heqv_cop.2)
  · intro hhf
    have hh₀_f : WeihrauchReducible h₀ f :=
      (weihrauchReducible_coprod_right f.toBaire h₀).trans (heqv_cop.2.trans hhf)
    exact hh₀_not (weihrauchReducible_totJump_of_weihrauchReducible hh₀_f)
  · exact heqv_cop.1.trans (coprod_weihrauchReducible_iff.mpr
      ⟨heqv_f.1.trans (weihrauchStrictLt_totJump f).1, hh₀_lt.1⟩)
  · intro hjh
    have heqv_jf : WeihrauchEquiv (totJump f) (f.toBaire.coprod h₀) :=
      ⟨hjh.trans heqv_cop.1, coprod_weihrauchReducible_iff.mpr
        ⟨heqv_f.1.trans (weihrauchStrictLt_totJump f).1, hh₀_lt.1⟩⟩
    rcases (isJoinIrreducibleProblem_iff.mp (isJoinIrreducibleProblem_totJump f)).2
        f.toBaire h₀ heqv_jf with hleft | hright
    · exact (weihrauchStrictLt_totJump f).2 (hleft.1.trans heqv_f.1)
    · exact hh₀_lt.2 hright.1

/-- **Theorem 3.17** (degree form): for every Weihrauch degree $d$, there exists $c$ with
$d < c < \mathsf{tJ}(d)$. -/
theorem exists_lt_between_self_totJumpDegree (d : WeihrauchDegree) :
    ∃ c : WeihrauchDegree, d < c ∧ c < totJumpDegree d := by
  obtain ⟨f, rfl⟩ := exists_baire_problem_degree_eq d
  obtain ⟨h, _, _, h1, h2⟩ := exists_weihrauchStrictLt_between_self_totJump f
  exact ⟨h.degree, Problem.degree_lt_degree_iff.mpr h1,
    by rw [totJumpDegree_degree]; exact Problem.degree_lt_degree_iff.mpr h2⟩

private lemma not_weihrauchReducible_lpoProblem_totJump_noncomputable :
    ¬ WeihrauchReducible lpoProblem
      (totJump (restrictDom Problem.idBaire noncomputableStreams)) := by
  classical
  let f := restrictDom Problem.idBaire noncomputableStreams
  have huniv_of_comp : ∀ x : ℕ → ℕ, Computable x →
      (totJump f).toMultifunction x = Set.univ := fun x hx ↦ by
    ext t
    simp only [mem_totJump_toMultifunction_iff, Set.mem_univ, iff_true]
    intro hval
    obtain ⟨⟨r, hr, hrd⟩, _⟩ := totJumpValid_iff.mp hval
    have hp_comp : Computable (tailStream (tailStream x)) := by
      have hshift : Computable fun n : ℕ ↦ x (n + 2) :=
        hx.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
      exact hshift.of_eq fun n ↦ by simp [tailStream_apply, Nat.add_assoc]
    have hr_comp : Computable r :=
      (isType2Computable_evalType2 (x 0)).computable_of_mem hp_comp hr
    have hf_eq : f.toBaire = f := toBaire_eq_self (by simp [f]) (by simp [f])
    rw [hf_eq, restrictDom_dom, Problem.idBaire_dom, Set.inter_univ,
      mem_noncomputableStreams_iff] at hrd
    exact (hrd hr_comp).elim
  intro hred
  obtain ⟨H, K, hcH, hcK, hpt⟩ := weihrauchReducible_iff_pointwise.mp hred
  let p₀ : ℕ → ℕ := fun _ ↦ 0
  have hp₀_false : false ∈ lpoProblem.toMultifunction p₀ :=
    mem_lpoProblem_toMultifunction_iff.mpr (by simp [p₀])
  obtain ⟨x₀, hx₀, u₀, hu₀, _, hK₀⟩ :=
    hpt (p := p₀) (x := p₀) (by simp [lpoProblem_ρX]) ⟨false, hp₀_false⟩
  have hu₀_eq : u₀ = x₀ := by simpa [totJump_ρX] using hu₀
  subst u₀
  have hx₀_comp : Computable x₀ := hcH.computable_of_mem (Computable.const 0) hx₀
  have hp₀_in0 : p₀ ∈ (totJump f).toMultifunction x₀ := by
    rw [huniv_of_comp x₀ hx₀_comp]; trivial
  obtain ⟨r₀, hr₀, b₀, hb₀_rep, hb₀_rel⟩ :=
    hK₀ (by simp [totJump_ρY] : p₀ ∈ (totJump f).ρY p₀) hp₀_in0
  have hb₀_false : b₀ = false := by
    cases b₀
    · rfl
    · obtain ⟨t, ht⟩ := (mem_lpoProblem_toMultifunction_iff.mp hb₀_rel).mp rfl
      simp [p₀] at ht
  subst b₀
  have hr₀_0 : r₀ 0 = 0 := by
    rw [lpoProblem_ρY, Representation.mem_bool_iff] at hb₀_rep
    rcases hb₀_rep with ⟨_, h0⟩ | ⟨h1, _⟩
    · exact h0
    · cases h1
  obtain ⟨M, hM⟩ := hcK.isType2Continuous.exists_cylinder_eq_of_mem hr₀ 1
  let p₁ : ℕ → ℕ := fun k ↦ if k < M then 0 else 1
  have hp₁_comp : Computable p₁ :=
    computable_ite_prop
      (Primrec.nat_lt.decide.to_comp.comp Computable.id (Computable.const M))
      (Computable.const 0) (Computable.const 1)
  have hpq_cyl : pairStream p₁ p₀ ∈ PiNat.cylinder (pairStream p₀ p₀) M :=
    PiNat.mem_cylinder_iff.mpr fun j hj ↦ by
      rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
      · obtain ⟨d, rfl⟩ : ∃ d, j = 2 * d := ⟨j / 2, by omega⟩
        have hdM : d < M := by omega
        simp [pairStream_two_mul, p₁, p₀, hdM]
      · obtain ⟨d, rfl⟩ : ∃ d, j = 2 * d + 1 := ⟨j / 2, by omega⟩
        simp [pairStream_two_mul_add_one]
  have hp₁_true : true ∈ lpoProblem.toMultifunction p₁ :=
    mem_lpoProblem_toMultifunction_iff.mpr ⟨fun _ ↦ ⟨M, by simp [p₁]⟩, fun _ ↦ rfl⟩
  obtain ⟨x₁, hx₁, u₁, hu₁, _, hK₁⟩ :=
    hpt (p := p₁) (x := p₁) (by simp [lpoProblem_ρX]) ⟨true, hp₁_true⟩
  have hu₁_eq : u₁ = x₁ := by simpa [totJump_ρX] using hu₁
  subst u₁
  have hx₁_comp : Computable x₁ := hcH.computable_of_mem hp₁_comp hx₁
  have hp₀_in1 : p₀ ∈ (totJump f).toMultifunction x₁ := by
    rw [huniv_of_comp x₁ hx₁_comp]; trivial
  obtain ⟨r₁, hr₁, b₁, hb₁_rep, hb₁_rel⟩ :=
    hK₁ (by simp [totJump_ρY] : p₀ ∈ (totJump f).ρY p₀) hp₀_in1
  have hb₁_true : b₁ = true :=
    (mem_lpoProblem_toMultifunction_iff.mp hb₁_rel).mpr ⟨M, by simp [p₁]⟩
  subst b₁
  have hr₁_0 : r₁ 0 = 1 := by
    rw [lpoProblem_ρY, Representation.mem_bool_iff] at hb₁_rep
    rcases hb₁_rep with ⟨h0, _⟩ | ⟨_, h1⟩
    · cases h0
    · exact h1
  have hr₁_eq0 : r₁ 0 = r₀ 0 := hM (pairStream p₁ p₀) hpq_cyl r₁ hr₁ 0 Nat.zero_lt_one
  omega

/-- **Theorem 3.18** (`jump.tex:1008-1024`): the range of $\mathsf{tJ}$ is not dense in the
Weihrauch lattice: there exist Baire-space problems $f <_{\mathrm{W}} g$ and $h$ with
$\mathsf{tJ}(f) <_{\mathrm{W}} h <_{\mathrm{W}} \mathsf{tJ}(g)$ such that no problem $h'$ in the
open interval $(\mathsf{tJ}(f), \mathsf{tJ}(g))$ lies in the Weihrauch range of $\mathsf{tJ}$. -/
theorem exists_nonempty_interval_totJump_disjoint_range :
    ∃ f g : Problem (ℕ → ℕ) (ℕ → ℕ),
      f.ρX = Representation.idBaire ∧ f.ρY = Representation.idBaire ∧
      g.ρX = Representation.idBaire ∧ g.ρY = Representation.idBaire ∧
      WeihrauchStrictLt f g ∧
      (∃ h : Problem (ℕ → ℕ) (ℕ → ℕ),
        h.ρX = Representation.idBaire ∧ h.ρY = Representation.idBaire ∧
        WeihrauchStrictLt (totJump f) h ∧ WeihrauchStrictLt h (totJump g)) ∧
      ∀ {X Y U V : Type*} (h' : Problem X Y) (h₀ : Problem U V),
        WeihrauchStrictLt (totJump f) h' → WeihrauchStrictLt h' (totJump g) →
        ¬ WeihrauchEquiv h' (totJump h₀) := by
  let f : Problem (ℕ → ℕ) (ℕ → ℕ) := restrictDom Problem.idBaire noncomputableStreams
  let g : Problem (ℕ → ℕ) (ℕ → ℕ) := Problem.idBaire
  have hfg : WeihrauchStrictLt f g := weihrauchStrictLt_restrictDom_noncomputableStreams_idBaire
  let lpoB : Problem (ℕ → ℕ) (ℕ → ℕ) := lpoProblem.toBaire
  have heqv_lpo : WeihrauchEquiv lpoB lpoProblem := (weihrauchEquiv_toBaire lpoProblem).symm
  let h : Problem (ℕ → ℕ) (ℕ → ℕ) := ((totJump f).coprod lpoB).toBaire
  have heqv_h : WeihrauchEquiv h ((totJump f).coprod lpoB) :=
    (weihrauchEquiv_toBaire _).symm
  refine ⟨f, g, by simp [f], by simp [f], Problem.idBaire_ρX, Problem.idBaire_ρY, hfg,
    ⟨h, Problem.toBaire_ρX _, Problem.toBaire_ρY _, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
    fun h' h₀ h1 h2 heqv ↦ ?_⟩
  · exact (weihrauchReducible_coprod_left (totJump f) lpoB).trans heqv_h.2
  · intro hhf
    exact not_weihrauchReducible_lpoProblem_totJump_noncomputable
      (heqv_lpo.2.trans ((weihrauchReducible_coprod_right (totJump f) lpoB).trans
        (heqv_h.2.trans hhf)))
  · exact heqv_h.1.trans (coprod_weihrauchReducible_iff.mpr
      ⟨weihrauchReducible_totJump_of_weihrauchReducible hfg.1,
       heqv_lpo.1.trans weihrauchStrictLt_lpoProblem_totJump_idBaire.1⟩)
  · intro hjh
    have heqv_jg : WeihrauchEquiv (totJump g) ((totJump f).coprod lpoB) :=
      ⟨hjh.trans heqv_h.1, coprod_weihrauchReducible_iff.mpr
        ⟨weihrauchReducible_totJump_of_weihrauchReducible hfg.1,
         heqv_lpo.1.trans weihrauchStrictLt_lpoProblem_totJump_idBaire.1⟩⟩
    rcases (isJoinIrreducibleProblem_iff.mp (isJoinIrreducibleProblem_totJump g)).2
        (totJump f) lpoB heqv_jg with hleft | hright
    · exact hfg.2 (weihrauchReducible_of_weihrauchReducible_totJump hleft.1)
    · exact weihrauchStrictLt_lpoProblem_totJump_idBaire.2 (hright.1.trans heqv_lpo.1)
  · have hfh₀ : WeihrauchReducible f h₀ :=
      weihrauchReducible_of_weihrauchReducible_totJump (h1.1.trans heqv.1)
    have hh₀g : WeihrauchReducible h₀ g :=
      weihrauchReducible_of_weihrauchReducible_totJump (heqv.2.trans h2.1)
    rcases eq_or_eq_of_restrictDom_noncomputableStreams_le_le_idBaire hfh₀ hh₀g with heq1 | heq2
    · exact h1.2 (heqv.1.trans (weihrauchEquiv_totJump_of_weihrauchEquiv heq1).1)
    · exact h2.2 ((weihrauchEquiv_totJump_of_weihrauchEquiv heq2).2.trans heqv.2)

/-- **Theorem 3.18** (degree form): there exist Weihrauch degrees $a < b$ such that the open
interval $(\mathsf{tJ}(a), \mathsf{tJ}(b))$ is nonempty and disjoint from
$\mathrm{Set.range}\;\mathsf{tJ}$. -/
theorem exists_nonempty_interval_totJumpDegree_disjoint_range :
    ∃ a b : WeihrauchDegree, a < b ∧
      (Set.Ioo (totJumpDegree a) (totJumpDegree b)).Nonempty ∧
      Disjoint (Set.Ioo (totJumpDegree a) (totJumpDegree b)) (Set.range totJumpDegree) := by
  obtain ⟨f, g, _, _, _, _, hfg, ⟨h, _, _, hh1, hh2⟩, hdisj⟩ :=
    exists_nonempty_interval_totJump_disjoint_range
  refine ⟨f.degree, g.degree, Problem.degree_lt_degree_iff.mpr hfg,
    ⟨h.degree, ?_, ?_⟩, Set.disjoint_left.mpr fun d hd ⟨c, hc_eq⟩ ↦ ?_⟩
  · rw [totJumpDegree_degree]; exact Problem.degree_lt_degree_iff.mpr hh1
  · rw [totJumpDegree_degree]; exact Problem.degree_lt_degree_iff.mpr hh2
  · subst d
    obtain ⟨h₀, rfl⟩ := exists_baire_problem_degree_eq c
    rw [totJumpDegree_degree, totJumpDegree_degree, totJumpDegree_degree, Set.mem_Ioo,
      Problem.degree_lt_degree_iff, Problem.degree_lt_degree_iff] at hd
    exact hdisj (totJump h₀) h₀ hd.1 hd.2 (WeihrauchEquiv.refl _)

end IntermediateAndNonDenseRange

end Papers.arxiv_2402_13163
