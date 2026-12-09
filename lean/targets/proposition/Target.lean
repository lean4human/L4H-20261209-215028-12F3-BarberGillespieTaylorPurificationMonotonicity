import Mathlib

/-- Computational-basis strings of n qubits. -/
abbrev BarberGillespieTaylorPurification.Qubits (n : ℕ) := Fin n → Bool

/-- The mass of one independently prepared bit. -/
def BarberGillespieTaylorPurification.bernoulliMass (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

/-- A CNOT or Toffoli gate with the required distinct qubits. -/
abbrev BarberGillespieTaylorPurification.Gate (n : ℕ) :=
  {p : Fin n × Fin n // p.1 ≠ p.2} ⊕
    {p : Fin n × Fin n × Fin n // p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}

/-- The qubits acted on by a gate. -/
def BarberGillespieTaylorPurification.gateSet {n : ℕ}
    : BarberGillespieTaylorPurification.Gate n → Finset (Fin n) :=
  Sum.elim (fun p => {p.val.1, p.val.2})
    (fun p => {p.val.1, p.val.2.1, p.val.2.2})

def BarberGillespieTaylorPurification.idealAction {n : ℕ}
    : BarberGillespieTaylorPurification.Gate n →
      BarberGillespieTaylorPurification.Qubits n → BarberGillespieTaylorPurification.Qubits n :=
  Sum.elim
    (fun p state => Function.update state p.val.2
      (if state p.val.1 then !state p.val.2 else state p.val.2))
    (fun p state => Function.update state p.val.2.2
      (if state p.val.1 && state p.val.2.1 then !state p.val.2.2 else state p.val.2.2))

def BarberGillespieTaylorPurification.idealRun {n : ℕ}
    (circuit : List (BarberGillespieTaylorPurification.Gate n))
    (state : BarberGillespieTaylorPurification.Qubits n) : BarberGillespieTaylorPurification.Qubits n :=
  circuit.foldl (fun current gate => BarberGillespieTaylorPurification.idealAction gate current) state

/-- The ideal circuit clears all nominated output bits on all inputs of weight at most `e`. -/
def BarberGillespieTaylorPurification.IsPurification {n : ℕ}
    (circuit : List (BarberGillespieTaylorPurification.Gate n))
    (outputs : Finset (Fin n)) (e : ℕ) : Prop :=
  ∀ state, hammingDist state (fun _ => false) ≤ e →
    ∀ i ∈ outputs, BarberGillespieTaylorPurification.idealRun circuit state i = false

noncomputable def BarberGillespieTaylorPurification.initialDistribution {n : ℕ}
    (p0 : ℝ) :
    (BarberGillespieTaylorPurification.Qubits n → ℝ) :=
  fun state => Finset.prod (Finset.univ : Finset (Fin n))
    (fun i => BarberGillespieTaylorPurification.bernoulliMass p0 (state i))

noncomputable def BarberGillespieTaylorPurification.depolarize {n : ℕ}
    (qubits : Finset (Fin n)) (p : ℝ)
    (distribution : (BarberGillespieTaylorPurification.Qubits n → ℝ)) :
    (BarberGillespieTaylorPurification.Qubits n → ℝ) := by
  classical
  exact fun state =>
    (1 - p) * distribution state +
      p / (2 ^ qubits.card : ℝ) *
        Finset.sum (Finset.univ.filter (fun candidate =>
          ∀ i, i ∉ qubits → candidate i = state i)) (fun other => distribution other)

noncomputable def BarberGillespieTaylorPurification.idleNoise {n : ℕ}
    (qubits : List (Fin n)) (p : ℝ)
    (distribution : (BarberGillespieTaylorPurification.Qubits n → ℝ)) :
    (BarberGillespieTaylorPurification.Qubits n → ℝ) :=
  qubits.foldl
    (fun current qubit => BarberGillespieTaylorPurification.depolarize {qubit} p current) distribution

noncomputable def BarberGillespieTaylorPurification.permute {n : ℕ}
    (gate : BarberGillespieTaylorPurification.Gate n)
    (distribution : (BarberGillespieTaylorPurification.Qubits n → ℝ)) :
    (BarberGillespieTaylorPurification.Qubits n → ℝ) :=
  fun state => distribution (BarberGillespieTaylorPurification.idealAction gate state)

noncomputable def BarberGillespieTaylorPurification.noisyStep {n : ℕ}
    (pI pC pT : ℝ) (gate : BarberGillespieTaylorPurification.Gate n)
    (distribution : (BarberGillespieTaylorPurification.Qubits n → ℝ)) :
    (BarberGillespieTaylorPurification.Qubits n → ℝ) := by
  classical
  exact
    let gateProbability := Sum.elim (fun _ => pC) (fun _ => pT) gate
    let afterGate := BarberGillespieTaylorPurification.depolarize
      (BarberGillespieTaylorPurification.gateSet gate) gateProbability
      (BarberGillespieTaylorPurification.permute gate distribution)
    BarberGillespieTaylorPurification.idleNoise
      (Finset.univ \ BarberGillespieTaylorPurification.gateSet gate).toList pI afterGate

noncomputable def BarberGillespieTaylorPurification.noisyRun {n : ℕ}
    (p0 pI pC pT : ℝ) (circuit : List (BarberGillespieTaylorPurification.Gate n)) :
    (BarberGillespieTaylorPurification.Qubits n → ℝ) :=
  circuit.foldl
    (fun distribution gate => BarberGillespieTaylorPurification.noisyStep pI pC pT gate distribution)
    (BarberGillespieTaylorPurification.initialDistribution p0)

/-- Expected fraction of nominated output bits that are true. -/
noncomputable def BarberGillespieTaylorPurification.pOut {n : ℕ}
    (p0 pI pC pT : ℝ) (circuit : List (BarberGillespieTaylorPurification.Gate n))
    (outputs : Finset (Fin n)) : ℝ := by
  classical
  exact
    Finset.sum outputs (fun i =>
      Finset.sum Finset.univ (fun state =>
        if state i then BarberGillespieTaylorPurification.noisyRun p0 pI pC pT circuit state
        else 0)) /
      (outputs.card : ℝ)

def BarberGillespieTaylorPurification.admissible (p0 pI pC pT : ℝ) : Prop :=
  0 ≤ p0 ∧ p0 < 1 / 2 ∧ 0 ≤ pI ∧ pI ≤ 1 ∧ 0 ≤ pC ∧ pC ≤ 1 ∧ 0 ≤ pT ∧ pT ≤ 1

/-- Barber, Gillespie and Taylor, arXiv:2209.05391v3, §3.2, PDF p. 20.
Coordinatewise nondecreasing output error for tight purification circuits
executed with one gate per round. -/
def wishpool_target_prop : Prop :=
  ∀ (n k e : ℕ) (circuit : List (BarberGillespieTaylorPurification.Gate n)) (outputs : Finset (Fin n)),
    1 ≤ k → k ≤ n → 1 ≤ e → e ≤ n → outputs.card = k →
      BarberGillespieTaylorPurification.IsPurification circuit outputs e →
      Finset.sum (Finset.range (e + 1)) (fun j => n.choose j) = 2 ^ (n - k) →
      (∀ p0 pI pC pT q0 qI qC qT : ℝ,
        BarberGillespieTaylorPurification.admissible p0 pI pC pT →
        BarberGillespieTaylorPurification.admissible q0 qI qC qT →
        p0 ≤ q0 → pI = qI → pC = qC → pT = qT →
          BarberGillespieTaylorPurification.pOut p0 pI pC pT circuit outputs ≤
          BarberGillespieTaylorPurification.pOut q0 qI qC qT circuit outputs) ∧
      (∀ p0 pI pC pT q0 qI qC qT : ℝ,
        BarberGillespieTaylorPurification.admissible p0 pI pC pT →
        BarberGillespieTaylorPurification.admissible q0 qI qC qT →
        pI ≤ qI → p0 = q0 → pC = qC → pT = qT →
          BarberGillespieTaylorPurification.pOut p0 pI pC pT circuit outputs ≤
          BarberGillespieTaylorPurification.pOut q0 qI qC qT circuit outputs) ∧
      (∀ p0 pI pC pT q0 qI qC qT : ℝ,
        BarberGillespieTaylorPurification.admissible p0 pI pC pT →
        BarberGillespieTaylorPurification.admissible q0 qI qC qT →
        pC ≤ qC → p0 = q0 → pI = qI → pT = qT →
          BarberGillespieTaylorPurification.pOut p0 pI pC pT circuit outputs ≤
          BarberGillespieTaylorPurification.pOut q0 qI qC qT circuit outputs) ∧
      (∀ p0 pI pC pT q0 qI qC qT : ℝ,
        BarberGillespieTaylorPurification.admissible p0 pI pC pT →
        BarberGillespieTaylorPurification.admissible q0 qI qC qT →
        pT ≤ qT → p0 = q0 → pI = qI → pC = qC →
          BarberGillespieTaylorPurification.pOut p0 pI pC pT circuit outputs ≤
          BarberGillespieTaylorPurification.pOut q0 qI qC qT circuit outputs)
