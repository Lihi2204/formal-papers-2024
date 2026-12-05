module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Barnoff, Curtis Bright, Jeffrey
   Shallit, "Using finite automata to compute the base-$b$ representation of the golden ratio
   and other quadratic irrationals", arXiv:2405.02727 (v1), https://arxiv.org/abs/2405.02727,
   DOI: https://doi.org/10.1007/978-3-031-71112-1_3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02727.Defs
import all Papers.arxiv_2405_02727.Defs

/-!
# Table 4 Refutation Certificates and Metallic-Mean Tree Checker

Provides canonical power-word dictionaries, automaton permutation invariance, fixed-transition
evaluation, and the verified kernel-checked refutation trees/DAGs for `sd2DFAO` (5 states),
`fd2PartialDFAO` (7 states), and `wal21DFAO` (11 states), supporting
`Papers.arxiv_2405_02727.Table4Minimality`.
-/

public section

namespace Papers.arxiv_2405_02727

private theorem partialDFAO_eval_eq {α σ Δ : Type*} (M : PartialDFAO α σ Δ) (w : List α) :
    M.eval w = M.evalFrom (some M.start) w := rfl

/-- Permute the state space of a `PartialDFAO` along `σ : Equiv.Perm Q`. -/
@[expose] def permuteDFAO {α Q Δ : Type*} (M : PartialDFAO α Q Δ) (σ : Equiv.Perm Q) :
    PartialDFAO α Q Δ where
  step q a := (M.step (σ.symm q) a).map σ
  start := σ M.start
  output q := M.output (σ.symm q)

/-- Start state of `permuteDFAO`. -/
@[simp] theorem permuteDFAO_start {α Q Δ : Type*} (M : PartialDFAO α Q Δ) (σ : Equiv.Perm Q) :
    (permuteDFAO M σ).start = σ M.start := rfl

/-- Step function of `permuteDFAO`. -/
@[simp] theorem permuteDFAO_step {α Q Δ : Type*} (M : PartialDFAO α Q Δ) (σ : Equiv.Perm Q)
    (q : Q) (a : α) :
    (permuteDFAO M σ).step q a = (M.step (σ.symm q) a).map σ := rfl

/-- Output function of `permuteDFAO`. -/
@[simp] theorem permuteDFAO_output {α Q Δ : Type*} (M : PartialDFAO α Q Δ) (σ : Equiv.Perm Q)
    (q : Q) :
    (permuteDFAO M σ).output q = M.output (σ.symm q) := rfl

private theorem permuteDFAO_evalFrom {α Q Δ : Type*} (M : PartialDFAO α Q Δ)
    (σ : Equiv.Perm Q) (s0 : Option Q) (w : List α) :
    (permuteDFAO M σ).evalFrom (s0.map σ) w = (M.evalFrom s0 w).map σ := by
  induction w generalizing s0 with
  | nil => rfl
  | cons a rest ih =>
    cases s0 with
    | none => simp [permuteDFAO]
    | some q =>
      simp only [Option.map_some, PartialDFAO.evalFrom_some_cons]
      have hs : (permuteDFAO M σ).step (σ q) a = (M.step q a).map σ := by
        simp [permuteDFAO]
      rw [hs]
      exact ih (M.step q a)

private theorem permuteDFAO_eval {α Q Δ : Type*} (M : PartialDFAO α Q Δ)
    (σ : Equiv.Perm Q) (w : List α) :
    (permuteDFAO M σ).eval w = (M.eval w).map σ := by
  rw [partialDFAO_eval_eq, partialDFAO_eval_eq]
  exact permuteDFAO_evalFrom M σ (some M.start) w

private theorem permuteDFAO_compute {α Q Δ : Type*} (M : PartialDFAO α Q Δ)
    (σ : Equiv.Perm Q) (w : List α) :
    (permuteDFAO M σ).compute w = M.compute w := by
  rw [PartialDFAO.compute_def, PartialDFAO.compute_def, permuteDFAO_eval]
  cases M.eval w with
  | none => rfl
  | some q => simp [permuteDFAO]

private theorem permuteDFAO_isCompliantMetallic {d₁ : ℕ} {Q Δ : Type*}
    {M : PartialDFAO (Fin (d₁ + 1)) Q Δ} {dict : List (List (Fin (d₁ + 1)) × Δ)}
    (σ : Equiv.Perm Q) (h : IsCompliantMetallicDFAO M dict) :
    IsCompliantMetallicDFAO (permuteDFAO M σ) dict := by
  rcases h with ⟨hloop, hsat, hdict⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [PartialDFAO.hasLeadingZeroLoop_iff] at hloop ⊢
    simp [permuteDFAO, hloop]
  · refine ⟨fun i hi ↦ ?_, fun i j k hij l hl h1 h2 ↦ ?_⟩
    · rw [PartialDFAO.hasTrans_iff] at hi
      simp only [permuteDFAO, Option.map_eq_some_iff] at hi
      rcases hi with ⟨r, hr, hr_eq⟩
      have hri : σ.symm i = r := by rw [← hr_eq]; simp
      rw [hri] at hr
      exact hsat.1 r hr
    · rw [PartialDFAO.hasTrans_iff] at h1 h2
      simp only [permuteDFAO, Option.map_eq_some_iff] at h1 h2
      rcases h1 with ⟨j', hj', hj_eq⟩
      rcases h2 with ⟨k', hk', _⟩
      have hjj : σ.symm j = j' := by rw [← hj_eq]; simp
      rw [hjj] at hk'
      exact hsat.2 (σ.symm i) j' k' (fun heq ↦ hij (σ.symm.injective (heq.trans hjj.symm)))
        l hl hj' hk'
  · intro entry hentry
    rw [permuteDFAO_compute]
    exact hdict entry hentry

/-- Permuting states preserves Ostrowski-base compliance and maps `bRel` via `σ.symm`. -/
theorem permuteDFAO_isCompliantOstrowski {c : ℕ} {Q S Δ : Type*}
    {M : PartialDFAO (Fin (c + 1)) Q Δ} {B : PartialDFA (Fin (c + 1)) S}
    {dict : List (List (Fin (c + 1)) × Δ)} {bRel : Q → S → Prop}
    (σ : Equiv.Perm Q) (hloop : M.HasLeadingZeroLoop 0)
    (hb : SatisfiesOstrowskiBaseEncoding M B bRel) (hdict : MatchesDictionary M dict) :
    (permuteDFAO M σ).HasLeadingZeroLoop 0 ∧
      SatisfiesOstrowskiBaseEncoding (permuteDFAO M σ) B (fun q s ↦ bRel (σ.symm q) s) ∧
      MatchesDictionary (permuteDFAO M σ) dict := by
  refine ⟨?_, ?_, ?_⟩
  · rw [PartialDFAO.hasLeadingZeroLoop_iff] at hloop ⊢
    simp [permuteDFAO, hloop]
  · refine
      { no_start_nonzero_self_loop := fun k hk htrans ↦ by
          rw [PartialDFAO.hasTrans_iff] at htrans
          simp only [permuteDFAO, Equiv.symm_apply_apply, Option.map_eq_some_iff] at htrans
          rcases htrans with ⟨r, hr, hr_eq⟩
          have hr_eq' : r = M.start := σ.injective hr_eq
          rw [hr_eq'] at hr
          exact hb.no_start_nonzero_self_loop k hk hr
        no_nonstart_self_loop := fun i hi k htrans ↦ by
          rw [PartialDFAO.hasTrans_iff] at htrans
          simp only [permuteDFAO, Option.map_eq_some_iff] at htrans
          rcases htrans with ⟨r, hr, hr_eq⟩
          have hri : σ.symm i = r := by rw [← hr_eq]; simp
          have hne : r ≠ M.start := fun heq ↦
            hi (by simpa [permuteDFAO] using congrArg σ (hri.trans heq))
          rw [hri] at hr
          exact hb.no_nonstart_self_loop r hne k hr
        start_related := by simpa [permuteDFAO] using hb.start_related
        at_most_one_base := fun i s t hne his hit ↦ hb.at_most_one_base (σ.symm i) s t hne his hit
        at_least_one_base := fun i ↦ hb.at_least_one_base (σ.symm i)
        transition_compat := fun i j s t k hB ⟨his, hjt⟩ htrans ↦ by
          rw [PartialDFAO.hasTrans_iff] at htrans
          simp only [permuteDFAO, Option.map_eq_some_iff] at htrans
          rcases htrans with ⟨r, hr, hr_eq⟩
          have hre : σ.symm j = r := by rw [← hr_eq]; simp
          exact hb.transition_compat (σ.symm i) r s t k hB ⟨his, hre ▸ hjt⟩ hr }
  · intro entry hentry
    rw [permuteDFAO_compute]
    exact hdict entry hentry

/-- Look up a fixed transition `(q, a)` in an association list `fixed`. -/
@[expose] def lookupFixed {n σ : ℕ} (fixed : List ((Fin n × Fin σ) × Fin n))
    (q : Fin n) (a : Fin σ) : Option (Fin n) :=
  match fixed with
  | [] => none
  | ((q', a'), r) :: rest => if q' == q && a' == a then some r else lookupFixed rest q a

/-- Evaluate a prefix `u` along `fixed` starting from state `q`. -/
@[expose] def evalFixed {n σ : ℕ} (fixed : List ((Fin n × Fin σ) × Fin n))
    (q : Fin n) : List (Fin σ) → Option (Fin n)
  | [] => some q
  | a :: u =>
    match lookupFixed fixed q a with
    | none => none
    | some r => evalFixed fixed r u

/-- Predicate stating that `M` agrees with every transition in `fixed`. -/
@[expose] def MatchesFixed {n σ : ℕ} {Δ : Type*} (M : PartialDFAO (Fin σ) (Fin n) Δ)
    (fixed : List ((Fin n × Fin σ) × Fin n)) : Prop :=
  ∀ e ∈ fixed, M.step e.1.1 e.1.2 = some e.2

/-- Predicate stating that all source and target states in `fixed` are `< k`. -/
@[expose] def FixedBound {n σ : ℕ} (k : ℕ) (fixed : List ((Fin n × Fin σ) × Fin n)) : Prop :=
  ∀ e ∈ fixed, e.1.1.val < k ∧ e.2.val < k

/-- Soundness of `lookupFixed` relative to `MatchesFixed`. -/
theorem lookupFixed_sound {n σ : ℕ} {Δ : Type*}
    {M : PartialDFAO (Fin σ) (Fin n) Δ} {fixed : List ((Fin n × Fin σ) × Fin n)}
    (hfix : MatchesFixed M fixed) {q r : Fin n} {a : Fin σ}
    (hlook : lookupFixed fixed q a = some r) : M.step q a = some r := by
  induction fixed with
  | nil => simp [lookupFixed] at hlook
  | cons hd rest ih =>
    rcases hd with ⟨⟨q', a'⟩, r'⟩
    simp only [lookupFixed] at hlook
    split_ifs at hlook with hcond
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, rfl⟩
      have heq : r' = r := Option.some.inj hlook
      subst heq
      exact hfix ((q', a'), r') (by simp)
    · exact ih (fun e he ↦ hfix e (by simp [he])) hlook

/-- Soundness of `evalFixed` relative to `MatchesFixed`. -/
theorem evalFixed_sound {n σ : ℕ} {Δ : Type*}
    {M : PartialDFAO (Fin σ) (Fin n) Δ} {fixed : List ((Fin n × Fin σ) × Fin n)}
    (hfix : MatchesFixed M fixed) {u : List (Fin σ)} {q0 q : Fin n}
    (heval : evalFixed fixed q0 u = some q) : M.evalFrom (some q0) u = some q := by
  induction u generalizing q0 with
  | nil =>
    simp only [evalFixed, Option.some.injEq] at heval
    subst heval; rfl
  | cons a rest ih =>
    simp only [evalFixed] at heval
    cases hl : lookupFixed fixed q0 a with
    | none => rw [hl] at heval; simp at heval
    | some r =>
      rw [hl] at heval
      rw [PartialDFAO.evalFrom_some_cons, lookupFixed_sound hfix hl]
      exact ih heval

/-- Swapping states `≥ k` preserves `MatchesFixed` for `FixedBound k fixed`. -/
theorem matchesFixed_permute_swap {n σ : ℕ} {Δ : Type*}
    {M : PartialDFAO (Fin σ) (Fin n) Δ} {k : ℕ} {fixed : List ((Fin n × Fin σ) × Fin n)}
    (hfix : MatchesFixed M fixed) (hbnd : FixedBound k fixed)
    {r kFin : Fin n} (hr : k ≤ r.val) (hk : kFin.val = k) :
    MatchesFixed (permuteDFAO M (Equiv.swap r kFin)) fixed := by
  intro e he
  have hlt := hbnd e he
  have h1 : e.1.1 ≠ r := fun h ↦ by subst h; omega
  have h2 : e.1.1 ≠ kFin := fun h ↦ by subst h; omega
  have h3 : e.2 ≠ r := fun h ↦ by subst h; omega
  have h4 : e.2 ≠ kFin := fun h ↦ by subst h; omega
  simp only [permuteDFAO, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne h1 h2,
    hfix e he, Option.map_some]
  exact congrArg some (Equiv.swap_apply_of_ne_of_ne h3 h4)

private inductive MetTree where
  | mn (i1 l1 i2 l2 : ℕ)
  | sl (p : ℕ)
  | mt (i1 l1 i2 l2 : ℕ)
  | br (i l : ℕ) (ch : List (ℕ × MetTree))
  deriving Repr

private def lookupChild {α : Type*} (rVal : ℕ) : List (ℕ × α) → Option α
  | [] => none
  | (key, sub) :: rest => if key == rVal then some sub else lookupChild rVal rest

private def checkMetTree (n d₁ : ℕ) [NeZero n] {b : ℕ}
    (dict : List (List (Fin (d₁ + 1)) × Fin b))
    (fuel : ℕ) (k : ℕ) (fixed : List ((Fin n × Fin (d₁ + 1)) × Fin n))
    (t : MetTree) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match t with
    | .mn i1 l1 i2 l2 =>
      match dict[i1]?, dict[i2]? with
      | some (w1, o1), some (w2, o2) =>
        (o1 != o2) && (w1.drop l1 == w2.drop l2) &&
        match evalFixed fixed 0 (w1.take l1), evalFixed fixed 0 (w2.take l2) with
        | some q1, some q2 => q1 == q2
        | _, _ => false
      | _, _ => false
    | .sl p =>
      if h : p < n then lookupFixed fixed ⟨p, h⟩ (Fin.last d₁) == some ⟨p, h⟩ else false
    | .mt i1 l1 i2 l2 =>
      match dict[i1]?, dict[i2]? with
      | some (w1, _), some (w2, _) =>
        if h1 : l1 < w1.length then
          if h2 : l2 < w2.length then
            (w1[l1] == Fin.last d₁) && (1 ≤ (w2[l2]).val) &&
            match evalFixed fixed 0 (w1.take l1), evalFixed fixed 0 (w2.take l2) with
            | some p, some q => lookupFixed fixed p (Fin.last d₁) == some q
            | _, _ => false
          else false
        else false
      | _, _ => false
    | .br i l ch =>
      match dict[i]? with
      | none => false
      | some (w, _) =>
        if hl : l < w.length then
          let a := w[l]
          match evalFixed fixed 0 (w.take l) with
          | none => false
          | some q =>
            if q.val < k then
              let limit := min (k + 1) n
              (List.finRange n).all fun r ↦
                if r.val < limit then
                  if a == Fin.last d₁ && r == q then true
                  else match lookupChild r.val ch with
                    | none => false
                    | some sub =>
                      checkMetTree n d₁ dict fuel (max k (r.val + 1)) (((q, a), r) :: fixed) sub
                else true
            else false
        else false

private theorem checkMetTree_sound {n d₁ b : ℕ} [NeZero n]
    {dict : List (List (Fin (d₁ + 1)) × Fin b)}
    (fuel : ℕ) (t : MetTree) (k : ℕ) (hk1 : 1 ≤ k)
    (fixed : List ((Fin n × Fin (d₁ + 1)) × Fin n))
    (hbnd : FixedBound k fixed)
    (hchk : checkMetTree n d₁ dict fuel k fixed t = true)
    (M : PartialDFAO (Fin (d₁ + 1)) (Fin n) (Fin b))
    (hm0 : M.start = 0)
    (hcomp : IsCompliantMetallicDFAO M dict)
    (hfix : MatchesFixed M fixed) : False := by
  induction fuel generalizing t k fixed M with
  | zero => simp [checkMetTree] at hchk
  | succ fuel ih =>
    cases t with
    | mn i1 l1 i2 l2 =>
      simp only [checkMetTree] at hchk
      cases hd1 : dict[i1]? with
      | none => rw [hd1] at hchk; simp at hchk
      | some e1 =>
        cases hd2 : dict[i2]? with
        | none => rw [hd1, hd2] at hchk; simp at hchk
        | some e2 =>
          rcases e1 with ⟨w1, o1⟩; rcases e2 with ⟨w2, o2⟩
          rw [hd1, hd2] at hchk
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hchk
          rcases hchk with ⟨⟨hne_o, hdrop⟩, heq⟩
          cases hev1 : evalFixed fixed 0 (w1.take l1) with
          | none => rw [hev1] at heq; simp at heq
          | some q1 =>
            cases hev2 : evalFixed fixed 0 (w2.take l2) with
            | none => rw [hev1, hev2] at heq; simp at heq
            | some q2 =>
              rw [hev1, hev2] at heq; simp only [beq_iff_eq] at heq; subst heq
              have hm1 : M.eval (w1.take l1) = some q1 := by
                rw [partialDFAO_eval_eq, hm0]; exact evalFixed_sound hfix hev1
              have hm2 : M.eval (w2.take l2) = some q1 := by
                rw [partialDFAO_eval_eq, hm0]; exact evalFixed_sound hfix hev2
              have hcomp1 : M.compute w1 = some o1 :=
                hcomp.2.2 (w1, o1) (List.mem_of_getElem? hd1)
              have hcomp2 : M.compute w2 = some o2 :=
                hcomp.2.2 (w2, o2) (List.mem_of_getElem? hd2)
              have hcw : M.compute w1 = M.compute w2 := by
                rw [PartialDFAO.compute_def, PartialDFAO.compute_def]
                conv_lhs => rw [← List.take_append_drop l1 w1, PartialDFAO.eval_append, hm1]
                conv_rhs => rw [← List.take_append_drop l2 w2, PartialDFAO.eval_append, hm2,
                  ← hdrop]
              rw [hcomp1, hcomp2] at hcw
              exact hne_o (Option.some.inj hcw)
    | sl p =>
      simp only [checkMetTree] at hchk
      split_ifs at hchk with hp
      simp only [beq_iff_eq] at hchk
      exact hcomp.2.1.1 ⟨p, hp⟩ (lookupFixed_sound hfix hchk)
    | mt i1 l1 i2 l2 =>
      simp only [checkMetTree] at hchk
      cases hd1 : dict[i1]? with
      | none => rw [hd1] at hchk; simp at hchk
      | some e1 =>
        cases hd2 : dict[i2]? with
        | none => rw [hd1, hd2] at hchk; simp at hchk
        | some e2 =>
          rcases e1 with ⟨w1, o1⟩; rcases e2 with ⟨w2, o2⟩
          rw [hd1, hd2] at hchk
          dsimp only at hchk
          split_ifs at hchk with h1 h2
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
          rcases hchk with ⟨⟨hw1, hw2⟩, heq⟩
          cases hev1 : evalFixed fixed 0 (w1.take l1) with
          | none => rw [hev1] at heq; simp at heq
          | some p =>
            cases hev2 : evalFixed fixed 0 (w2.take l2) with
            | none => rw [hev1, hev2] at heq; simp at heq
            | some q =>
              rw [hev1, hev2] at heq
              dsimp only at heq
              cases hlp : lookupFixed fixed p (Fin.last d₁) with
              | none => rw [hlp] at heq; simp at heq
              | some q' =>
                rw [hlp] at heq; simp only [beq_iff_eq] at heq
                have hq'q : q' = q := Option.some.inj heq
                subst q'
                have hstep_pq : M.step p (Fin.last d₁) = some q := lookupFixed_sound hfix hlp
                have hnone : M.step q w2[l2] = none := by
                  have hne : p ≠ q := fun hpq ↦ hcomp.2.1.1 p (hpq ▸ hstep_pq)
                  cases hst : M.step q w2[l2] with
                  | none => rfl
                  | some r => exact absurd hst (hcomp.2.1.2 p q r hne w2[l2] hw2 hstep_pq)
                have hm2 : M.eval (w2.take l2) = some q := by
                  rw [partialDFAO_eval_eq, hm0]; exact evalFixed_sound hfix hev2
                have hcomp2 : M.compute w2 = some o2 :=
                  hcomp.2.2 (w2, o2) (List.mem_of_getElem? hd2)
                have hspl : w2 = w2.take l2 ++ w2[l2] :: w2.drop (l2 + 1) := by
                  have := List.take_append_drop l2 w2
                  rw [List.drop_eq_getElem_cons h2] at this
                  exact this.symm
                rw [PartialDFAO.compute_def, hspl, PartialDFAO.eval_append, hm2,
                  PartialDFAO.evalFrom_some_cons, hnone, PartialDFAO.evalFrom_none] at hcomp2
                simp at hcomp2
    | br i l ch =>
      simp only [checkMetTree] at hchk
      cases hd : dict[i]? with
      | none => rw [hd] at hchk; simp at hchk
      | some e =>
        rcases e with ⟨w, o⟩
        rw [hd] at hchk
        dsimp only at hchk
        split_ifs at hchk with hl
        cases hev : evalFixed fixed 0 (w.take l) with
        | none => rw [hev] at hchk; simp at hchk
        | some q =>
          rw [hev] at hchk
          dsimp only at hchk
          split_ifs at hchk with hqk
          have hmq : M.eval (w.take l) = some q := by
            rw [partialDFAO_eval_eq, hm0]; exact evalFixed_sound hfix hev
          have hcw : M.compute w = some o := hcomp.2.2 (w, o) (List.mem_of_getElem? hd)
          have hspl : w = w.take l ++ w[l] :: w.drop (l + 1) := by
            have := List.take_append_drop l w
            rw [List.drop_eq_getElem_cons hl] at this
            exact this.symm
          cases hstep : M.step q w[l] with
          | none =>
            rw [PartialDFAO.compute_def, hspl, PartialDFAO.eval_append, hmq,
              PartialDFAO.evalFrom_some_cons, hstep, PartialDFAO.evalFrom_none] at hcw
            simp at hcw
          | some r =>
            by_cases hrk : r.val < k
            · have hr_all := List.all_eq_true.mp hchk r (List.mem_finRange r)
              have hr_lim : r.val < min (k + 1) n := lt_min (by omega) r.isLt
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hr_lim h] at hr_all
              by_cases hpr : w[l] == Fin.last d₁ && r == q
              · simp only [Bool.and_eq_true, beq_iff_eq] at hpr
                rcases hpr with ⟨ha, rfl⟩
                rw [ha] at hstep
                exact hcomp.2.1.1 r hstep
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpr] at hr_all
                cases hfind : lookupChild r.val ch with
                | none => rw [hfind] at hr_all; simp at hr_all
                | some sub =>
                  rw [hfind] at hr_all
                  have hmax : max k (r.val + 1) = k := max_eq_left (by omega)
                  rw [hmax] at hr_all
                  have hbnd' : FixedBound k (((q, w[l]), r) :: fixed) := by
                    intro e' he'
                    rcases List.mem_cons.mp he' with rfl | he''
                    · exact ⟨hqk, hrk⟩
                    · exact hbnd e' he''
                  have hfix' : MatchesFixed M (((q, w[l]), r) :: fixed) := by
                    intro e' he'
                    rcases List.mem_cons.mp he' with rfl | he''
                    · exact hstep
                    · exact hfix e' he''
                  exact ih sub k hk1 (((q, w[l]), r) :: fixed) hbnd' hr_all M hm0 hcomp hfix'
            · have hk_lt_n : k < n := by have := r.isLt; omega
              let kFin : Fin n := ⟨k, hk_lt_n⟩
              have hkFin : kFin.val = k := rfl
              have hr_all := List.all_eq_true.mp hchk kFin (List.mem_finRange kFin)
              have hr_lim : kFin.val < min (k + 1) n := by
                rw [hkFin]; exact lt_min (by omega) hk_lt_n
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hr_lim h] at hr_all
              have hnot_pr : ¬ (w[l] == Fin.last d₁ && kFin == q) = true := by
                simp only [Bool.and_eq_true, beq_iff_eq, not_and]
                intro _ heq
                have := congrArg Fin.val heq
                omega
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_pr] at hr_all
              cases hfind : lookupChild kFin.val ch with
              | none => rw [hfind] at hr_all; simp at hr_all
              | some sub =>
                rw [hfind] at hr_all
                have hmax : max k (kFin.val + 1) = k + 1 := by
                  rw [hkFin]; exact max_eq_right (by omega)
                rw [hmax] at hr_all
                let σ := Equiv.swap r kFin
                let M' := permuteDFAO M σ
                have hm0' : M'.start = 0 := by
                  have h0_ne_r : (0 : Fin n) ≠ r := fun h ↦ by
                    have hv : (0 : Fin n).val = r.val := congrArg Fin.val h
                    rw [Fin.val_zero] at hv; omega
                  have h0_ne_k : (0 : Fin n) ≠ kFin := fun h ↦ by
                    have hv : (0 : Fin n).val = kFin.val := congrArg Fin.val h
                    rw [Fin.val_zero, hkFin] at hv; omega
                  simp [M', permuteDFAO, σ, hm0, Equiv.swap_apply_of_ne_of_ne h0_ne_r h0_ne_k]
                have hcomp' : IsCompliantMetallicDFAO M' dict :=
                  permuteDFAO_isCompliantMetallic σ hcomp
                have hfix_old : MatchesFixed M' fixed :=
                  matchesFixed_permute_swap hfix hbnd (by omega) hkFin
                have hstep' : M'.step q w[l] = some kFin := by
                  have hq_ne_r : q ≠ r := fun h ↦ by subst h; omega
                  have hq_ne_k : q ≠ kFin := fun h ↦ by subst h; omega
                  simp [M', permuteDFAO, σ, Equiv.symm_swap,
                    Equiv.swap_apply_of_ne_of_ne hq_ne_r hq_ne_k, hstep]
                have hfix' : MatchesFixed M' (((q, w[l]), kFin) :: fixed) := by
                  intro e' he'
                  rcases List.mem_cons.mp he' with rfl | he''
                  · exact hstep'
                  · exact hfix_old e' he''
                have hbnd' : FixedBound (k + 1) (((q, w[l]), kFin) :: fixed) := by
                  intro e' he'
                  rcases List.mem_cons.mp he' with rfl | he''
                  · dsimp only; exact ⟨by omega, by rw [hkFin]; omega⟩
                  · have := hbnd e' he''; exact ⟨by omega, by omega⟩
                exact ih sub (k + 1) (by omega) (((q, w[l]), kFin) :: fixed)
                  hbnd' hr_all M' hm0' hcomp' hfix'

private theorem refute_metallic_of_tree {n d₁ b : ℕ} [NeZero n]
    {dict : List (List (Fin (d₁ + 1)) × Fin b)}
    (fuel : ℕ) (t : MetTree)
    (hchk : checkMetTree n d₁ dict fuel 1 [((0, 0), 0)] t = true) :
    ¬ ∃ M : PartialDFAO (Fin (d₁ + 1)) (Fin n) (Fin b),
      IsCompliantMetallicDFAO M dict := by
  rintro ⟨M, hcomp⟩
  let σ := Equiv.swap M.start (0 : Fin n)
  let M' := permuteDFAO M σ
  have hcomp' : IsCompliantMetallicDFAO M' dict := permuteDFAO_isCompliantMetallic σ hcomp
  have hm0 : M'.start = 0 := by simp [M', permuteDFAO, σ]
  have hloop : M'.step 0 0 = some 0 := by
    have := hcomp'.1
    rw [PartialDFAO.hasLeadingZeroLoop_iff, hm0] at this
    exact this
  have hfix : MatchesFixed M' [((0, 0), 0)] := by
    intro e he; simp only [List.mem_singleton] at he; subst he; exact hloop
  have hbnd : FixedBound (n := n) (σ := d₁ + 1) 1 [((0, 0), 0)] := by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    simp only [Fin.val_zero, zero_lt_one, and_self]
  exact checkMetTree_sound fuel t 1 le_rfl [((0, 0), 0)] hbnd hchk M' hm0 hcomp' hfix

/-- Explicit `sd2CanonPowerDict 29` entry list. -/
@[expose] def sd2PowerWords : List (List (Fin 3) × Fin 2) := [
  ([0], 0),
  ([1], 0),
  ([1, 0], 1),
  ([2, 0], 1),
  ([1, 1, 1], 0),
  ([1, 0, 2, 0], 1),
  ([1, 0, 0, 1, 1], 0),
  ([2, 0, 1, 0, 1], 1),
  ([1, 2, 0, 0, 0, 0], 0),
  ([1, 1, 0, 1, 1, 0, 0], 0),
  ([1, 0, 1, 1, 0, 1, 0, 0], 0),
  ([1, 0, 0, 0, 1, 0, 2, 0, 0], 0),
  ([2, 0, 0, 1, 0, 0, 1, 1, 1], 0),
  ([1, 1, 1, 1, 2, 0, 1, 0, 2, 0], 1),
  ([1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1], 0),
  ([1, 0, 1, 0, 0, 0, 2, 0, 0, 1, 0, 1], 0),
  ([2, 0, 2, 0, 0, 1, 1, 1, 2, 0, 0, 0], 1),
  ([1, 2, 0, 1, 2, 0, 0, 0, 0, 0, 1, 1, 0], 1),
  ([1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0], 1),
  ([1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0], 1),
  ([1, 0, 0, 1, 1, 1, 0, 0, 0, 2, 0, 1, 2, 0, 1, 1], 0),
  ([2, 0, 1, 0, 1, 2, 0, 0, 1, 2, 0, 1, 1, 0, 0, 1], 0),
  ([1, 2, 0, 0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 1, 0, 1, 0], 1),
  ([1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 2, 0, 0, 2, 0, 2, 0], 1),
  ([1, 0, 1, 1, 0, 1, 2, 0, 1, 1, 0, 0, 0, 2, 0, 1, 0, 1, 1], 0),
  ([1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 2, 0, 0, 0, 0, 1], 0),
  ([2, 0, 0, 1, 0, 2, 0, 1, 0, 0, 2, 0, 1, 1, 0, 1, 1, 0, 1, 0], 1),
  ([1, 1, 1, 2, 0, 0, 1, 2, 0, 2, 0, 1, 0, 0, 1, 1, 0, 1, 0, 2, 0], 1),
  ([1, 1, 0, 0, 0, 2, 0, 0, 1, 0, 1, 2, 0, 1, 2, 0, 1, 1, 0, 0, 1, 1], 0),
  ([1, 0, 1, 0, 0, 1, 1, 1, 2, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1], 0)
]

/-- Explicit `fd2CanonPowerDict 54` entry list. -/
@[expose] def fd2PowerWords : List (List (Fin 2) × Fin 2) := [
  ([0], 0),
  ([1], 1),
  ([1, 0], 0),
  ([1, 0, 1], 0),
  ([1, 0, 0, 0, 0], 1),
  ([1, 0, 0, 1, 0, 0], 1),
  ([1, 0, 1, 0, 1, 0, 0], 1),
  ([1, 0, 0, 0, 1, 0, 0, 0, 1], 1),
  ([1, 0, 1, 0, 0, 0, 1, 0, 0, 0], 0),
  ([1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0], 0),
  ([1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1], 0),
  ([1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0], 1),
  ([1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1], 1),
  ([1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], 0),
  ([1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], 1),
  ([1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0], 1),
  ([1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1], 1),
  ([1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1], 0),
  ([1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0], 1),
  ([1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0], 1),
  ([1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0], 1),
  ([1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], 1),
  ([1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0
    ], 0),
  ([1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1,
    0, 1], 0),
  ([1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0,
    1, 0, 0], 1),
  ([1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0,
    0, 1, 0, 0, 1], 1),
  ([1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 1, 0, 1], 0),
  ([1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0,
    1, 0, 1, 0, 0, 1, 0, 0], 1),
  ([1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 1, 0, 0], 1),
  ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], 1),
  ([1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0,
    1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0], 0),
  ([1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1,
    0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0], 0),
  ([1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1,
    0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1], 1),
  ([1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1], 0),
  ([1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], 1),
  ([1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1,
    0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], 1),
  ([1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0,
    0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], 1),
  ([1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1,
    0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], 1),
  ([1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0,
    1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0], 1),
  ([1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0,
    0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0], 1),
  ([1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0,
    0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1], 1),
  ([1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0,
    1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0], 0),
  ([1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1,
    0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1], 1),
  ([1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0,
    0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0
    ], 0),
  ([1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    1, 0], 0),
  ([1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1,
    0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0,
    0, 0, 0, 1], 1),
  ([1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0,
    1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0,
    0, 1, 0, 1, 0], 0),
  ([1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0,
    0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 1], 1),
  ([1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0,
    0, 0, 0, 0, 0, 0, 1, 0], 0),
  ([1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0,
    0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 1, 0, 1], 0),
  ([1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], 1),
  ([1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0,
    0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0,
    1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], 1),
  ([1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0,
    1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0,
    0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0], 1),
  ([1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1], 1),
  ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0,
    0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0,
    0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1], 1)
]

/-- Explicit `wal21CanonPowerDict 27` entry list. -/
@[expose] def wal21PowerWords : List (List (Fin 3) × Fin 2) := [
  ([0], 0),
  ([1], 0),
  ([1, 0], 1),
  ([1, 0, 1], 0),
  ([1, 0, 0, 0], 1),
  ([1, 0, 1, 1, 0], 1),
  ([1, 0, 0, 0, 1, 0], 1),
  ([1, 0, 2, 0, 0, 0, 1], 0),
  ([1, 0, 0, 1, 0, 1, 1, 0], 1),
  ([1, 0, 2, 0, 1, 1, 0, 1, 0], 1),
  ([1, 0, 0, 2, 0, 1, 0, 0, 0, 1], 0),
  ([1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0], 1),
  ([1, 0, 1, 0, 0, 1, 0, 2, 0, 2, 0, 1], 1),
  ([1, 1, 0, 0, 2, 0, 2, 0, 1, 0, 2, 0, 0], 0),
  ([1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 1, 0, 1], 0),
  ([2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0], 1),
  ([1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0], 1),
  ([2, 0, 0, 1, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 1, 1, 0], 1),
  ([1, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0], 1),
  ([2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1], 0),
  ([1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], 1),
  ([2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1], 0),
  ([1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0], 1),
  ([2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 1, 1, 0], 1),
  ([1, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1], 1),
  ([1, 0, 0, 0, 0, 2, 0, 1, 1, 0, 1, 0, 0, 2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 0], 0),
  ([1, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 2, 0, 1, 0, 1], 1),
  ([1, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0], 0)
]

private def sd2Tree : MetTree :=
    .br 1 0 [(0, .mn 2 1 0 0), (1, .br 3 0 [(1, .mt 3 0 4 1), (2, .br 2 1 [(0, .mn 2 2 0 1), (1,
    .mn 2 2 1 1), (2, .mt 3 0 5 2), (3, .br 8 1 [(0, .mt 17 4 1 0), (2, .br 3 1 [(0, .mn 3 2 0
    1), (1, .mn 3 2 1 1), (2, .mn 8 5 3 1), (3, .br 10 2 [(0, .mn 7 4 1 0), (1, .mn 7 5 1 1),
    (2, .mt 8 1 10 3), (3, .br 6 2 [(0, .mn 7 4 1 0), (1, .br 4 1 [(0, .mn 7 5 0 1), (1, .mn 7 4
    4 2), (2, .mn 9 6 2 1), (3, .mn 4 3 2 2), (4, .br 5 2 [(0, .mn 5 3 0 0), (1, .mn 17 12 8 5),
    (2, .mn 17 12 8 5), (4, .mt 25 14 4 2)])]), (2, .mt 8 1 6 3), (3, .mn 7 4 6 4), (4, .br 5 2
    [(0, .mn 5 3 0 0), (1, .mt 17 4 4 1), (2, .br 6 3 [(0, .mn 7 5 0 1), (1, .mn 7 5 1 1), (2,
    .mt 26 5 6 4), (3, .mn 6 5 2 2), (4, .mn 7 4 6 4)]), (4, .mt 17 4 6 3)])]), (4, .br 5 2 [(0,
    .mn 5 3 0 0), (1, .mt 16 2 4 1), (2, .br 17 4 [(0, .mt 17 4 1 0), (1, .mt 17 4 4 1), (2, .br
    6 2 [(0, .br 4 1 [(0, .mn 16 11 0 0), (1, .mn 16 11 0 0), (2, .mt 28 14 4 2), (3, .mn 6 5 2
    2), (4, .br 9 2 [(0, .mn 7 4 1 0), (1, .mn 7 4 6 4), (2, .mt 28 14 9 3), (3, .mn 7 5 6 5),
    (4, .mn 7 4 4 2)])]), (1, .br 10 3 [(0, .mn 17 12 0 0), (1, .br 15 3 [(0, .mn 7 4 1 0), (1,
    .mn 10 7 2 1), (2, .mn 10 7 3 1), (3, .br 4 1 [(0, .mn 29 22 7 4), (1, .mn 15 11 7 4), (2,
    .mn 15 11 7 4), (3, .mn 7 4 4 2), (4, .mn 12 9 7 5)]), (4, .mn 7 5 1 1)]), (2, .mt 24 13 25
    6), (3, .mn 17 12 8 5), (4, .br 15 3 [(0, .mn 7 4 1 0), (1, .mn 17 13 1 1), (2, .mt 25 14 7
    4), (3, .mn 24 19 7 5), (4, .mn 10 8 7 5)])]), (2, .mt 17 4 6 3), (3, .mn 8 6 2 2), (4, .br
    11 3 [(0, .mn 7 4 1 0), (1, .mn 8 5 2 1), (2, .mn 8 5 3 1), (3, .mn 8 6 7 5), (4, .br 6 3
    [(0, .mn 7 5 0 1), (1, .mn 7 5 1 1), (2, .mn 22 16 8 5), (3, .mn 12 8 7 4), (4, .mn 7 4 6
    4)])])]), (3, .mt 17 4 5 2)]), (4, .mt 16 2 10 3)])]), (4, .br 5 2 [(0, .mn 5 3 0 0), (1,
    .mt 5 2 4 1), (2, .br 16 2 [(0, .mt 16 2 1 0), (1, .mt 16 2 4 1), (2, .br 12 2 [(0, .br 4 1
    [(0, .mn 16 11 0 0), (1, .mn 16 11 0 0), (2, .mt 22 7 4 2), (3, .br 6 2 [(0, .mn 6 5 2 2),
    (1, .mn 22 17 1 1), (2, .mt 22 7 6 3), (3, .br 10 2 [(0, .mn 9 7 2 2), (1, .mn 6 5 2 2), (2,
    .mn 14 11 2 2), (3, .mn 4 3 2 2), (4, .mn 4 3 3 2)]), (4, .mn 14 11 2 2)]), (4, .br 4 2 [(0,
    .mn 7 4 1 0), (1, .mn 16 10 9 5), (2, .mn 7 4 4 2), (3, .mn 4 3 2 2), (4, .mn 4 3 3 2)])]),
    (1, .br 6 2 [(0, .br 7 2 [(0, .mn 7 4 1 0), (1, .br 4 1 [(0, .mn 17 12 0 0), (1, .br 10 2
    [(0, .mn 7 5 0 1), (1, .mn 7 5 1 1), (2, .mn 15 10 7 3), (3, .mn 15 10 7 3), (4, .mn 10 7 2
    1)]), (2, .mt 28 14 4 2), (3, .mn 7 4 4 2), (4, .mn 6 5 3 2)]), (2, .mt 19 13 17 4), (3, .mn
    7 4 1 0), (4, .mn 7 4 6 4)]), (1, .br 7 2 [(0, .mn 7 4 1 0), (1, .br 10 2 [(0, .mn 7 5 0 1),
    (1, .mn 7 5 1 1), (2, .mt 19 13 10 3), (3, .mn 17 12 8 5), (4, .mn 10 7 2 1)]), (2, .mt 16 2
    17 4), (3, .br 4 1 [(0, .mn 7 5 0 1), (1, .mn 7 4 4 2), (2, .mt 28 14 4 2), (3, .br 10 2
    [(0, .mn 12 8 7 4), (1, .mn 10 7 2 1), (2, .mn 15 10 7 3), (3, .mn 4 3 2 2), (4, .mn 4 3 3
    2)]), (4, .mn 4 3 2 2)]), (4, .br 4 1 [(0, .mn 7 5 0 1), (1, .mn 7 4 4 2), (2, .mn 9 6 2 1),
    (3, .br 10 2 [(0, .mn 12 8 7 4), (1, .mn 10 7 2 1), (2, .mn 15 11 7 4), (3, .mn 4 3 2 2),
    (4, .mn 4 3 3 2)]), (4, .mn 4 3 3 2)])]), (2, .mt 16 2 6 3), (3, .mn 8 6 2 2), (4, .mn 8 6 3
    2)]), (2, .mt 16 2 12 3), (3, .br 6 2 [(0, .mn 11 9 2 2), (1, .mn 8 5 2 1), (2, .mn 8 5 3
    1), (3, .mn 8 6 2 2), (4, .mn 8 6 2 2)]), (4, .mn 8 6 3 2)]), (3, .mt 16 2 5 2)]), (4, .mt 5
    2 7 2)])]), (3, .mt 8 1 5 2), (4, .br 3 1 [(0, .mn 3 2 0 1), (1, .mn 3 2 1 1), (2, .mt 3 0 7
    2), (3, .br 10 2 [(0, .mn 7 4 1 0), (1, .mn 7 5 1 1), (2, .mt 3 0 10 3), (3, .br 6 2 [(0,
    .mn 7 4 1 0), (1, .br 4 1 [(0, .mn 7 5 0 1), (1, .mn 7 4 4 2), (2, .mn 9 6 2 1), (3, .mn 4 3
    2 2), (4, .mt 15 6 4 2)]), (2, .mt 3 0 6 3), (3, .mn 7 4 6 4), (4, .mt 8 1 6 3)]), (4, .mt 8
    1 10 3)]), (4, .mt 8 1 7 2)])])])])]

private def fd2Tree : MetTree :=
    .br 1 0 [(1, .br 2 1 [(0, .mn 3 2 1 0), (1, .mn 2 2 1 1), (2, .br 4 2 [(0, .mn 4 4 0 0), (1,
    .mt 1 0 5 3), (2, .mn 4 5 2 2), (3, .br 3 2 [(0, .mt 26 23 1 0), (1, .mn 3 3 1 1), (3, .mt 3
    2 5 3), (4, .br 4 3 [(0, .mn 4 4 0 0), (1, .mn 4 4 2 1), (2, .br 6 3 [(0, .mn 26 35 1 0),
    (1, .mt 1 0 6 4), (2, .mn 7 8 3 2), (3, .br 5 3 [(0, .mn 5 5 0 0), (1, .mn 17 22 7 8), (2,
    .mn 5 6 2 2), (4, .mn 5 6 2 2), (5, .br 5 4 [(0, .mn 5 5 0 0), (1, .mn 5 5 2 1), (2, .mn 17
    22 7 8), (3, .mn 5 6 2 2), (4, .mn 22 29 5 5), (5, .mn 8 8 5 4), (6, .br 5 5 [(0, .mn 5 6 0
    1), (1, .mn 22 30 4 5), (2, .mn 5 6 2 2), (3, .mn 22 30 4 5), (4, .mn 5 6 3 3), (5, .mt 42
    17 28 6), (6, .mn 8 9 5 5)])])]), (4, .mt 45 8 6 4), (5, .br 5 3 [(0, .mn 5 5 0 0), (1, .br
    8 4 [(0, .mn 20 28 0 1), (1, .mn 7 7 3 1), (2, .mn 19 26 2 2), (3, .mn 7 8 3 2), (4, .mt 29
    30 15 5), (5, .br 6 4 [(0, .mn 6 6 0 0), (1, .mn 10 12 7 8), (2, .mn 8 7 4 2), (3, .mn 10 12
    7 8), (4, .mn 7 9 3 3), (6, .br 6 5 [(0, .mn 6 6 0 0), (1, .mn 6 6 2 1), (2, .mn 10 12 7 8),
    (3, .mn 6 7 2 2), (4, .mn 8 10 6 7), (5, .mn 8 9 6 6), (6, .mn 8 8 6 5)])]), (6, .br 6 4
    [(0, .mn 6 6 0 0), (1, .br 8 5 [(0, .mn 26 36 1 1), (1, .mn 18 24 2 1), (2, .mn 7 8 3 2),
    (3, .mn 18 24 8 9), (4, .mt 50 42 8 6), (5, .mn 29 40 3 2), (6, .br 15 5 [(0, .mn 7 9 0 1),
    (1, .mn 10 13 1 1), (2, .mn 8 7 4 2), (3, .mn 10 13 1 1), (4, .mn 7 9 3 3), (5, .mn 10 12 7
    8)])]), (2, .mn 6 7 2 2), (3, .mt 31 41 5 3), (4, .br 8 5 [(0, .mn 14 18 0 0), (1, .mn 18 24
    2 1), (2, .mn 7 8 3 2), (3, .mn 14 18 8 9), (4, .mt 29 30 8 6), (5, .mn 7 9 3 3), (6, .br 15
    5 [(0, .mn 7 9 0 1), (1, .mn 29 40 3 2), (2, .mn 8 7 4 2), (3, .mn 29 39 13 15), (4, .mn 7 9
    3 3), (5, .mn 8 10 6 7)])]), (6, .mt 36 23 15 5)])]), (2, .mn 5 6 2 2), (4, .br 8 4 [(0, .mn
    5 6 0 1), (1, .mn 7 7 3 1), (2, .mn 5 6 2 2), (3, .mn 7 8 3 2), (4, .mn 5 6 3 3), (5, .br 6
    4 [(0, .mn 6 6 0 0), (1, .mn 12 16 3 3), (2, .mn 8 7 4 2), (3, .mn 12 16 3 3), (4, .mn 7 9 3
    3), (6, .br 6 5 [(0, .mn 6 6 0 0), (1, .mn 6 6 2 1), (2, .mn 12 16 3 3), (3, .mn 6 7 2 2),
    (4, .mn 8 8 5 4), (5, .mn 8 9 5 5), (6, .mn 8 8 6 5)])]), (6, .br 6 4 [(0, .mn 6 6 0 0), (1,
    .mn 16 22 3 3), (2, .mn 6 7 2 2), (3, .mn 16 22 3 3), (4, .br 8 5 [(0, .mn 14 18 0 0), (1,
    .mn 18 24 2 1), (2, .mn 7 8 3 2), (3, .mn 7 9 3 3), (4, .mn 18 24 9 11), (5, .mn 7 9 3 3),
    (6, .br 15 5 [(0, .mn 7 9 0 1), (1, .mn 25 35 3 3), (2, .mn 8 7 4 2), (3, .mn 25 35 3 3),
    (4, .mn 7 9 3 3), (5, .mn 8 10 5 6)])]), (6, .mt 54 13 15 5)])]), (5, .mt 29 13 6 4), (6,
    .br 5 4 [(0, .mn 5 5 0 0), (1, .mn 5 5 2 1), (2, .br 8 4 [(0, .mn 20 28 0 1), (1, .mn 7 7 3
    1), (2, .mn 19 26 2 2), (3, .mn 7 8 3 2), (4, .mt 29 30 15 5), (5, .br 6 4 [(0, .mn 6 6 0
    0), (1, .mn 10 12 7 8), (2, .mn 8 7 4 2), (3, .mn 10 12 7 8), (4, .mn 7 9 3 3), (6, .mn 10
    12 7 8)]), (6, .mn 7 8 3 2)]), (3, .mn 5 6 2 2), (4, .mt 45 8 10 5), (5, .br 8 4 [(0, .mn 5
    6 0 1), (1, .mn 7 7 3 1), (2, .mn 5 6 2 2), (3, .mn 7 8 3 2), (4, .mn 5 6 3 3), (5, .br 6 4
    [(0, .mn 6 6 0 0), (1, .mn 17 22 7 8), (2, .mn 8 7 4 2), (3, .mn 17 22 7 8), (4, .mn 7 9 3
    3), (6, .mn 8 9 5 5)]), (6, .mt 29 13 15 5)]), (6, .mt 29 13 10 5)])])]), (3, .br 5 3 [(0,
    .mn 5 5 0 0), (1, .br 6 3 [(0, .mn 8 9 4 4), (1, .mn 8 9 4 4), (2, .mn 8 9 4 4), (3, .mn 8 9
    4 4), (4, .mn 23 30 12 14), (5, .br 8 4 [(0, .mn 8 9 4 4), (1, .mt 30 40 15 5), (2, .mn 8 9
    4 4), (3, .mn 8 9 4 4), (4, .mt 34 36 15 5), (5, .mn 23 31 12 15), (6, .br 6 4 [(0, .mn 6 6
    0 0), (1, .mn 23 32 1 1), (2, .mt 31 39 3 2), (3, .mn 23 32 4 5), (4, .br 15 5 [(0, .mn 12
    16 0 1), (1, .br 8 5 [(0, .mn 8 9 4 4), (1, .mn 18 24 2 1), (2, .mn 54 71 33 40), (3, .mn 8
    9 4 4), (4, .mn 21 27 10 11), (5, .mn 21 28 10 12), (6, .mn 8 9 4 4)]), (2, .mn 12 16 2 2),
    (3, .mt 34 39 5 3), (4, .mn 12 16 3 3), (5, .mn 12 14 10 11)]), (6, .mt 23 31 15 5)])])]),
    (2, .mn 7 9 2 2), (4, .br 6 3 [(0, .mn 5 5 0 0), (1, .mn 5 5 2 1), (2, .mn 7 9 3 3), (3, .mn
    8 8 4 3), (4, .mn 5 6 3 3), (5, .br 8 4 [(0, .mn 5 6 0 1), (1, .mn 7 7 3 1), (2, .mn 5 6 2
    2), (3, .mn 7 9 3 3), (4, .mn 5 6 3 3), (5, .br 6 4 [(0, .mn 6 6 0 0), (1, .mn 8 9 4 4), (2,
    .mn 8 7 4 2), (3, .mn 8 8 4 3), (4, .mn 7 9 3 3), (6, .br 6 5 [(0, .mn 6 6 0 0), (1, .mn 6 6
    2 1), (2, .mn 8 9 4 4), (3, .mn 8 8 4 3), (4, .mn 8 8 5 4), (5, .mn 8 9 5 5), (6, .mn 8 8 6
    5)])]), (6, .br 6 4 [(0, .mn 6 6 0 0), (1, .mn 16 22 3 3), (2, .mn 16 21 10 12), (3, .mn 16
    20 10 11), (4, .br 8 5 [(0, .mn 8 9 4 4), (1, .mn 18 24 2 1), (2, .mn 7 8 3 2), (3, .mn 7 9
    3 3), (4, .mn 18 24 9 11), (5, .mn 7 9 3 3), (6, .br 15 5 [(0, .mn 7 9 0 1), (1, .mn 8 9 4
    4), (2, .mn 8 7 4 2), (3, .mn 8 8 4 3), (4, .mn 7 9 3 3), (5, .mn 8 10 5 6)])]), (6, .mt 54
    13 15 5)])])]), (5, .br 5 4 [(0, .mn 5 5 0 0), (1, .mn 5 5 2 1), (2, .br 6 3 [(0, .mn 8 9 4
    4), (1, .mn 8 9 4 4), (2, .mn 8 9 4 4), (3, .mn 8 9 4 4), (4, .mn 23 30 12 14), (5, .mn 8 9
    4 4), (6, .br 8 4 [(0, .mn 8 9 4 4), (1, .mt 1 0 15 5), (2, .mn 8 9 4 4), (3, .mn 8 9 4 4),
    (4, .mt 34 36 15 5), (5, .mt 30 40 15 5), (6, .mn 23 31 12 15)])]), (3, .mn 9 12 4 5), (4,
    .mt 3 2 10 5), (5, .mt 29 13 10 5), (6, .br 5 5 [(0, .mn 5 6 0 1), (1, .mn 7 7 3 1), (2, .mn
    5 6 2 2), (3, .br 6 3 [(0, .mn 8 9 4 4), (1, .mn 8 9 4 4), (2, .mn 8 9 4 4), (3, .mn 8 9 4
    4), (4, .mt 3 2 6 4), (5, .mn 8 9 4 4), (6, .mn 8 9 4 4)]), (4, .mn 5 6 3 3), (5, .mt 29 13
    28 6), (6, .br 6 3 [(0, .mn 8 9 4 4), (1, .mn 8 9 5 5), (2, .mn 8 9 5 5), (3, .mn 8 9 5 5),
    (4, .mt 3 2 6 4), (5, .mt 29 13 6 4), (6, .br 6 4 [(0, .mn 6 6 0 0), (1, .mn 8 9 4 4), (2,
    .mn 8 7 4 2), (3, .mn 8 8 4 3), (4, .mn 7 9 3 3), (5, .mn 8 9 5 5)])])])])]), (4, .mt 3 2 7
    4), (5, .br 5 3 [(0, .mn 5 5 0 0), (1, .br 4 4 [(0, .mn 4 5 0 1), (1, .mt 54 11 9 5), (2,
    .mn 4 5 2 2), (3, .br 6 3 [(0, .mn 10 12 1 0), (1, .mn 20 27 2 1), (2, .br 7 4 [(0, .mn 13
    15 7 7), (1, .mn 54 72 33 41), (2, .mn 8 7 4 2), (3, .mn 13 15 7 7), (4, .mn 7 9 3 3), (6,
    .br 7 5 [(0, .mn 13 16 1 0), (1, .mn 8 8 5 4), (2, .mn 54 73 33 42), (3, .mn 8 8 4 3), (4,
    .mn 8 8 6 5), (5, .mn 13 16 7 8), (6, .mn 13 15 7 7)])]), (3, .br 7 4 [(0, .mn 12 16 0 1),
    (1, .mn 10 13 1 1), (2, .mn 17 21 12 14), (3, .mn 10 11 7 7), (4, .mn 17 22 7 8), (6, .br 7
    5 [(0, .mn 18 24 0 0), (1, .mn 19 25 2 1), (2, .mn 10 13 1 1), (3, .mn 17 22 7 8), (4, .mn
    20 27 8 9), (5, .mn 10 12 7 8), (6, .mt 35 38 14 6)])]), (4, .mt 36 21 6 4), (5, .mn 21 28
    10 12), (6, .br 7 4 [(0, .mn 29 41 0 1), (1, .br 8 4 [(0, .mn 20 28 0 1), (1, .mt 30 40 15
    5), (2, .mn 12 15 3 2), (3, .mn 54 74 17 20), (4, .mt 34 36 15 5), (5, .mn 20 28 8 10), (6,
    .mn 23 31 12 15)]), (2, .mn 29 41 2 2), (3, .mt 41 56 5 3), (4, .br 8 4 [(0, .mn 20 28 0 1),
    (1, .mn 7 7 3 1), (2, .mn 19 26 2 2), (3, .mn 7 9 3 3), (4, .mt 29 30 15 5), (5, .mn 19 26 8
    10), (6, .br 6 4 [(0, .mn 6 6 0 0), (1, .mn 10 12 7 8), (2, .mn 8 7 4 2), (3, .mn 10 12 7
    8), (4, .mn 7 9 3 3), (5, .mn 8 8 4 3)])]), (6, .mt 29 30 6 4)])]), (4, .mn 4 5 3 3), (5,
    .br 7 4 [(0, .mn 18 24 0 0), (1, .br 6 3 [(0, .mn 8 10 4 5), (1, .mn 8 10 4 5), (2, .mn 8 10
    4 5), (3, .mn 8 10 4 5), (4, .mn 23 30 12 14), (5, .mn 8 10 4 5), (6, .br 8 4 [(0, .mn 8 10
    4 5), (1, .mt 30 40 15 5), (2, .mn 8 10 4 5), (3, .mn 8 10 4 5), (4, .mt 34 36 15 5), (5,
    .mn 8 10 4 5), (6, .mn 23 31 12 15)])]), (2, .mn 7 9 2 2), (3, .mn 9 12 4 5), (4, .br 6 3
    [(0, .mn 8 10 4 5), (1, .mn 8 10 4 5), (2, .mn 7 9 3 3), (3, .mn 8 8 4 3), (4, .mt 30 13 6
    4), (5, .mn 7 9 3 3), (6, .br 8 4 [(0, .mn 8 10 4 5), (1, .mn 7 7 3 1), (2, .mn 8 10 4 5),
    (3, .mn 7 9 3 3), (4, .mt 30 13 15 5), (5, .mn 7 9 3 3), (6, .br 6 4 [(0, .mn 6 6 0 0), (1,
    .mn 8 10 4 5), (2, .mn 8 7 4 2), (3, .mn 8 9 4 4), (4, .mn 7 9 3 3), (5, .mn 8 8 6 5)])])]),
    (6, .br 7 5 [(0, .mn 18 24 0 0), (1, .mn 9 12 1 1), (2, .br 6 3 [(0, .mn 8 10 4 5), (1, .mn
    8 10 4 5), (2, .mn 8 10 4 5), (3, .mn 8 10 4 5), (4, .mn 23 30 12 14), (5, .mn 8 10 4 5),
    (6, .mn 8 10 4 5)]), (3, .mn 9 12 5 6), (4, .mt 28 11 14 6), (5, .mn 9 12 4 5), (6, .mt 30
    13 14 6)])]), (6, .br 7 4 [(0, .mt 23 24 1 0), (1, .br 6 3 [(0, .mn 10 12 1 0), (1, .mn 12
    14 3 1), (2, .br 9 5 [(0, .mn 15 19 0 0), (1, .br 11 5 [(0, .mn 34 47 0 0), (1, .mn 35 46 8
    7), (2, .mn 29 40 3 2), (3, .mn 36 50 8 9), (4, .mn 35 47 8 8), (5, .mn 54 72 33 41), (6,
    .mn 54 72 33 41)]), (2, .mn 15 18 8 8), (3, .mt 38 30 5 3), (4, .br 11 5 [(0, .mn 34 47 0
    0), (1, .mn 35 46 8 7), (2, .mn 29 40 3 2), (3, .mn 21 29 3 3), (4, .mn 35 47 8 8), (5, .mn
    40 56 3 3), (6, .mn 21 29 3 3)]), (5, .mt 38 32 7 4)]), (3, .mn 10 13 1 1), (4, .mn 23 30 12
    14), (5, .mn 23 31 7 8), (6, .br 6 4 [(0, .mn 6 6 0 0), (1, .mn 23 32 1 1), (2, .mt 23 31 3
    2), (3, .mn 23 32 5 6), (4, .br 8 4 [(0, .mn 6 7 0 1), (1, .mn 35 47 8 8), (2, .mn 6 7 2 2),
    (3, .mn 9 12 4 5), (4, .mn 6 7 3 3), (5, .mn 8 9 4 4), (6, .mn 8 9 6 6)]), (5, .mt 23 31 7
    4)])]), (2, .mt 48 16 3 2), (3, .mt 37 11 5 3), (4, .br 9 5 [(0, .mt 46 15 1 0), (1, .br 6 3
    [(0, .mn 10 12 1 0), (1, .mt 32 35 6 4), (2, .mn 7 9 3 3), (3, .br 11 5 [(0, .mn 16 22 3 3),
    (1, .mn 13 16 12 15), (2, .mn 17 22 12 15), (3, .mn 16 22 3 3), (4, .mn 17 22 12 15), (5,
    .mn 17 22 12 15), (6, .mn 16 22 3 3)]), (4, .mt 21 15 6 4), (5, .br 11 5 [(0, .mn 14 18 0
    0), (1, .mt 40 55 18 6), (2, .mn 7 8 3 2), (3, .mn 14 18 8 9), (4, .mn 21 27 10 11), (5, .mn
    7 9 3 3), (6, .mn 42 58 10 12)]), (6, .br 8 4 [(0, .mn 10 13 1 1), (1, .mn 7 7 3 1), (2, .mn
    18 23 8 8), (3, .mn 7 9 3 3), (4, .mt 39 41 15 5), (5, .mn 17 22 7 8), (6, .mn 10 12 7
    8)])]), (2, .mt 46 15 3 2), (3, .mt 21 8 5 3), (4, .br 6 3 [(0, .mn 10 12 1 0), (1, .mn 9 12
    1 1), (2, .mn 7 9 3 3), (3, .mn 8 8 4 3), (4, .mt 28 11 6 4), (5, .mn 12 16 3 3), (6, .br 8
    4 [(0, .mn 6 7 0 1), (1, .mn 7 7 3 1), (2, .mn 6 7 2 2), (3, .mn 7 9 3 3), (4, .mn 6 7 3 3),
    (5, .mn 7 9 3 3), (6, .mn 7 9 3 3)])]), (5, .mt 16 11 7 4)]), (6, .mt 12 7 9 5)])]), (2, .mt
    35 7 3 2), (4, .br 4 4 [(0, .mn 4 5 0 1), (1, .mt 1 0 9 5), (2, .mn 4 5 2 2), (3, .br 6 3
    [(0, .mn 5 5 0 0), (1, .mn 5 5 2 1), (2, .mn 16 22 3 3), (3, .mn 8 8 4 3), (4, .mn 5 6 3 3),
    (5, .br 7 4 [(0, .mn 6 6 0 0), (1, .mn 12 16 3 3), (2, .mn 8 7 4 2), (3, .mn 10 11 7 7), (4,
    .mn 7 9 3 3), (6, .br 7 5 [(0, .mn 6 6 0 0), (1, .mn 6 6 2 1), (2, .mn 12 16 3 3), (3, .mn 8
    8 4 3), (4, .mn 8 8 5 4), (5, .mn 10 12 7 8), (6, .mn 8 8 6 5)])]), (6, .br 6 4 [(0, .mn 6 6
    0 0), (1, .mn 16 22 3 3), (2, .mt 54 13 3 2), (3, .mt 31 15 5 3), (4, .br 8 4 [(0, .mn 5 6 0
    1), (1, .mt 1 0 15 5), (2, .mn 5 6 2 2), (3, .mn 16 22 3 3), (4, .mn 5 6 3 3), (5, .mn 8 9 4
    4), (6, .mn 8 9 5 5)]), (5, .mt 54 13 7 4)])]), (4, .mn 4 5 3 3), (5, .br 7 4 [(0, .mn 18 24
    0 0), (1, .br 6 3 [(0, .mn 5 5 0 0), (1, .mn 5 5 2 1), (2, .mn 8 10 4 5), (3, .mn 8 9 5 5),
    (4, .mn 5 6 3 3), (5, .mn 8 10 4 5), (6, .br 8 4 [(0, .mn 5 6 0 1), (1, .mt 29 40 15 5), (2,
    .mn 5 6 2 2), (3, .mn 8 10 4 5), (4, .mn 5 6 3 3), (5, .mn 8 10 4 5), (6, .br 6 4 [(0, .mn 6
    6 0 0), (1, .mn 8 10 4 5), (2, .mn 8 7 4 2), (3, .mn 8 9 4 4), (4, .mn 8 9 5 5), (5, .mn 8 8
    6 5)])])]), (2, .mn 7 9 2 2), (3, .mn 9 12 4 5), (4, .br 6 3 [(0, .mn 5 5 0 0), (1, .mn 5 5
    2 1), (2, .mn 7 9 3 3), (3, .mn 8 8 4 3), (4, .mn 5 6 3 3), (5, .mn 7 9 3 3), (6, .br 8 4
    [(0, .mn 5 6 0 1), (1, .mn 7 7 3 1), (2, .mn 5 6 2 2), (3, .mn 7 9 3 3), (4, .mn 5 6 3 3),
    (5, .mn 7 9 3 3), (6, .br 6 4 [(0, .mn 6 6 0 0), (1, .mn 8 10 4 5), (2, .mn 8 7 4 2), (3,
    .mn 8 9 4 4), (4, .mn 7 9 3 3), (5, .mn 8 8 6 5)])])]), (6, .br 7 5 [(0, .mn 18 24 0 0), (1,
    .mn 7 9 3 3), (2, .br 6 3 [(0, .mn 5 5 0 0), (1, .mn 5 5 2 1), (2, .mn 8 10 4 5), (3, .mn 8
    9 5 5), (4, .mn 5 6 3 3), (5, .mn 8 10 4 5), (6, .mn 5 6 2 2)]), (3, .br 6 3 [(0, .mn 5 5 0
    0), (1, .mn 5 5 2 1), (2, .mn 8 8 4 3), (3, .mn 8 8 4 3), (4, .mn 5 6 3 3), (5, .mn 8 8 4
    3), (6, .mn 8 8 4 3)]), (4, .mt 5 3 14 6), (5, .mn 9 12 4 5), (6, .mt 29 13 14 6)])]), (6,
    .br 7 4 [(0, .mt 14 10 1 0), (1, .br 9 5 [(0, .mt 32 13 1 0), (1, .br 6 3 [(0, .mn 5 5 0 0),
    (1, .mn 5 5 2 1), (2, .mn 12 16 3 3), (3, .mn 8 9 5 5), (4, .mn 5 6 3 3), (5, .br 11 5 [(0,
    .mn 12 16 3 3), (1, .mn 16 22 3 3), (2, .mn 13 16 7 8), (3, .mn 8 10 6 7), (4, .mt 48 58 18
    6), (5, .mn 12 16 3 3), (6, .mn 12 16 3 3)]), (6, .br 8 4 [(0, .mn 5 6 0 1), (1, .mn 16 22 3
    3), (2, .mn 5 6 2 2), (3, .mn 12 16 3 3), (4, .mn 5 6 3 3), (5, .mn 8 10 5 6), (6, .mn 12 16
    3 3)])]), (2, .mt 32 17 3 2), (3, .mt 32 13 5 3), (4, .br 6 3 [(0, .mn 5 5 0 0), (1, .mn 5 5
    2 1), (2, .mn 12 16 3 3), (3, .mn 8 8 4 3), (4, .mn 5 6 3 3), (5, .mn 16 22 3 3), (6, .br 8
    4 [(0, .mn 5 6 0 1), (1, .mn 9 12 4 5), (2, .mn 5 6 2 2), (3, .mn 9 12 4 5), (4, .mn 5 6 3
    3), (5, .mn 8 9 4 4), (6, .mn 8 9 5 5)])]), (5, .mt 32 13 7 4)]), (2, .mt 23 10 3 2), (3,
    .mt 14 6 5 3), (4, .br 9 5 [(0, .mt 50 12 1 0), (1, .br 6 3 [(0, .mn 5 5 0 0), (1, .mn 5 5 2
    1), (2, .mn 7 9 3 3), (3, .mn 8 9 5 5), (4, .mn 5 6 3 3), (5, .br 11 5 [(0, .mn 14 18 0 0),
    (1, .mt 40 55 18 6), (2, .mn 7 8 3 2), (3, .mn 7 9 3 3), (4, .mn 21 27 10 11), (5, .mn 7 9 3
    3), (6, .mn 25 35 3 3)]), (6, .br 8 4 [(0, .mn 5 6 0 1), (1, .mn 7 7 3 1), (2, .mn 5 6 2 2),
    (3, .mn 7 9 3 3), (4, .mn 5 6 3 3), (5, .mn 8 10 5 6), (6, .mn 12 16 3 3)])]), (2, .mt 34 9
    3 2), (3, .mt 25 8 5 3), (4, .br 6 3 [(0, .mn 5 5 0 0), (1, .mn 5 5 2 1), (2, .mn 7 9 3 3),
    (3, .mn 8 8 4 3), (4, .mn 5 6 3 3), (5, .br 11 5 [(0, .mn 12 16 3 3), (1, .mn 16 22 3 3),
    (2, .mn 7 8 3 2), (3, .mn 7 9 3 3), (4, .mn 16 22 3 3), (5, .mn 7 9 3 3), (6, .mn 7 9 3
    3)]), (6, .br 8 4 [(0, .mn 5 6 0 1), (1, .mn 7 7 3 1), (2, .mn 5 6 2 2), (3, .mn 7 9 3 3),
    (4, .mn 5 6 3 3), (5, .mn 7 9 3 3), (6, .mn 7 9 3 3)])]), (5, .mt 16 11 7 4)]), (6, .mt 7 4
    9 5)])]), (5, .mt 5 3 7 4), (6, .br 4 4 [(0, .mn 4 5 0 1), (1, .mt 1 0 9 5), (2, .mn 4 5 2
    2), (3, .br 5 4 [(0, .mn 5 5 0 0), (1, .mn 5 5 2 1), (2, .br 6 3 [(0, .mn 10 12 1 0), (1,
    .mn 20 27 2 1), (2, .br 7 4 [(0, .mn 13 15 7 7), (1, .mn 54 73 33 42), (2, .mn 8 7 4 2), (3,
    .mn 13 15 7 7), (4, .mn 7 9 3 3), (6, .mn 54 72 33 41)]), (3, .br 7 4 [(0, .mn 12 16 0 1),
    (1, .mn 20 27 8 9), (2, .mn 17 21 12 14), (3, .mn 10 11 7 7), (4, .mn 17 22 7 8), (6, .mn 10
    13 7 9)]), (4, .mt 36 21 6 4), (5, .mn 21 28 10 12), (6, .mn 20 27 9 11)]), (3, .br 6 3 [(0,
    .mn 8 9 5 5), (1, .mn 8 8 4 3), (2, .br 7 4 [(0, .mn 11 13 8 8), (1, .mn 8 9 5 5), (2, .mn 8
    7 4 2), (3, .mn 8 9 5 5), (4, .mn 7 9 3 3), (6, .mn 8 8 4 3)]), (3, .mn 8 8 4 3), (4, .mt 3
    2 6 4), (5, .br 7 4 [(0, .mn 6 6 0 0), (1, .mn 8 9 5 5), (2, .mn 8 7 4 2), (3, .mn 8 9 5 5),
    (4, .mn 7 9 3 3), (6, .mn 8 8 4 3)]), (6, .mt 26 35 6 4)]), (4, .mt 3 2 10 5), (5, .br 7 4
    [(0, .mn 29 41 0 1), (1, .br 6 3 [(0, .mn 17 22 7 8), (1, .mn 17 22 7 8), (2, .mn 17 22 7
    8), (3, .mn 17 22 7 8), (4, .mn 28 39 3 3), (5, .mn 17 22 7 8), (6, .mn 17 22 7 8)]), (2,
    .mn 18 25 9 12), (3, .mn 10 11 7 7), (4, .br 6 3 [(0, .mn 10 12 1 0), (1, .mn 19 25 2 1),
    (2, .mn 7 9 3 3), (3, .mn 17 22 7 8), (4, .mt 29 30 6 4), (5, .mn 7 9 3 3), (6, .mn 19 25 9
    11)]), (6, .mn 10 12 7 8)]), (6, .mt 29 13 10 5)]), (4, .mn 4 5 3 3), (5, .br 6 3 [(0, .mn 8
    10 4 5), (1, .mt 1 0 6 4), (2, .br 7 4 [(0, .mn 13 15 7 7), (1, .mn 8 10 4 5), (2, .mn 8 7 4
    2), (3, .mn 8 9 4 4), (4, .mn 7 9 3 3), (6, .br 5 4 [(0, .mn 5 5 0 0), (1, .mn 5 5 2 1), (2,
    .mn 8 10 4 5), (3, .mn 8 8 4 3), (4, .mn 5 6 2 2), (5, .mn 8 9 4 4), (6, .mn 8 8 5 4)])]),
    (3, .br 7 4 [(0, .mn 18 22 8 7), (1, .mn 8 10 4 5), (2, .mn 8 7 4 2), (3, .mn 8 9 4 4), (4,
    .mn 8 8 4 3), (6, .br 5 4 [(0, .mn 5 5 0 0), (1, .mn 5 5 2 1), (2, .mn 8 10 4 5), (3, .mn 8
    8 4 3), (4, .mn 8 10 4 5), (5, .mn 8 9 4 4), (6, .mn 8 8 5 4)])]), (4, .mt 3 2 6 4), (5, .br
    7 4 [(0, .mn 6 6 0 0), (1, .mn 8 10 4 5), (2, .mn 8 7 4 2), (3, .mn 8 9 4 4), (4, .mn 7 9 3
    3), (6, .br 5 4 [(0, .mn 5 5 0 0), (1, .mn 5 5 2 1), (2, .mn 8 10 4 5), (3, .mn 8 8 4 3),
    (4, .mn 8 9 4 4), (5, .mn 8 9 4 4), (6, .mn 8 8 5 4)])]), (6, .mt 5 3 6 4)]), (6, .mt 5 3 9
    5)])])])])])])]

/-- No 5-state compliant metallic-mean DFAO matches `sd2PowerWords`. -/
theorem sd2PowerWords_not_compliant :
    ¬ ∃ M : PartialDFAO (Fin 3) (Fin 5) (Fin 2),
      IsCompliantMetallicDFAO M sd2PowerWords :=
  refute_metallic_of_tree 16 sd2Tree (by decide)

/-- No 7-state compliant metallic-mean DFAO matches `fd2PowerWords`. -/
theorem fd2PowerWords_not_compliant :
    ¬ ∃ M : PartialDFAO (Fin 2) (Fin 7) (Fin 2),
      IsCompliantMetallicDFAO M fd2PowerWords :=
  refute_metallic_of_tree 16 fd2Tree (by decide)

end Papers.arxiv_2405_02727
