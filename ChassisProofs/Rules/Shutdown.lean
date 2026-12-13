import ChassisProofs.Rules.Aero

/-!
# Shutdown Circuit (IC.9, T.3.3, T.9.4): statements and proofs

`Live c closed rOn cOn n`: net `n` is live in the circuit with the switches
`closed` says are closed, relays conducting when `rOn` and controller outputs
counting when `cOn`. It is the least relation closed under the rules, so a net
is live exactly when some chain of conductors reaches it from a source.
-/

namespace Chassis

inductive Live (c : Circuit) (closed : String → Bool) (rOn cOn : Bool) : String → Prop
  | src {s : CSource} : s ∈ c.sources → Live c closed rOn cOn s.positive
  | fuse {f : CFuse} : f ∈ c.fuses → Live c closed rOn cOn f.a → Live c closed rOn cOn f.b
  | fuse' {f : CFuse} : f ∈ c.fuses → Live c closed rOn cOn f.b → Live c closed rOn cOn f.a
  | sw {s : CSwitch} {p : String × String} : s ∈ c.switches → closed s.id = true → p ∈ s.contacts →
      Live c closed rOn cOn p.1 → Live c closed rOn cOn p.2
  | sw' {s : CSwitch} {p : String × String} : s ∈ c.switches → closed s.id = true → p ∈ s.contacts →
      Live c closed rOn cOn p.2 → Live c closed rOn cOn p.1
  | relay {r : CRelay} {p : String × String} : rOn = true → r ∈ c.relays → Live c closed rOn cOn r.coil →
      p ∈ r.contacts → Live c closed rOn cOn p.1 → Live c closed rOn cOn p.2
  | relay' {r : CRelay} {p : String × String} : rOn = true → r ∈ c.relays → Live c closed rOn cOn r.coil →
      p ∈ r.contacts → Live c closed rOn cOn p.2 → Live c closed rOn cOn p.1
  | ctrl {k : CController} {o : String} : cOn = true → k ∈ c.controllers → Live c closed rOn cOn k.supply →
      o ∈ k.outputs → Live c closed rOn cOn o

/-! ## The computed live set -/

theorem contains_iff {S : List String} {x : String} : S.contains x = true ↔ x ∈ S := by simp

theorem pairAdd_mem {S : List String} {p : String × String} {x : String} (h : x ∈ pairAdd S p) :
    (p.1 ∈ S ∧ x = p.2) ∨ (p.2 ∈ S ∧ x = p.1) := by
  unfold pairAdd at h
  simp only [List.mem_append] at h
  rcases h with h | h
  · split at h
    · rename_i h1; exact Or.inl ⟨contains_iff.mp h1, List.mem_singleton.mp h⟩
    · simp at h
  · split at h
    · rename_i h1; exact Or.inr ⟨contains_iff.mp h1, List.mem_singleton.mp h⟩
    · simp at h

theorem stepAdd_sound {c : Circuit} {closed : String → Bool} {rOn cOn : Bool} {S : List String}
    (hS : ∀ x ∈ S, Live c closed rOn cOn x) {x : String} (h : x ∈ stepAdd c closed rOn cOn S) :
    Live c closed rOn cOn x := by
  unfold stepAdd at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_filter] at h
  rcases h with ((⟨f, hf, hx⟩ | ⟨s, ⟨hs, hcl⟩, p, hp, hx⟩) | hr) | hk
  · rcases pairAdd_mem hx with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact Live.fuse hf (hS _ h1)
    · exact Live.fuse' hf (hS _ h1)
  · rcases pairAdd_mem hx with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · exact Live.sw hs hcl hp (hS _ h1)
    · exact Live.sw' hs hcl hp (hS _ h1)
  · split at hr
    · rename_i hrOn
      simp only [List.mem_flatMap, List.mem_filter] at hr
      obtain ⟨r, ⟨hr, hcoil⟩, p, hp, hx⟩ := hr
      have hc := hS _ (contains_iff.mp hcoil)
      rcases pairAdd_mem hx with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · exact Live.relay hrOn hr hc hp (hS _ h1)
      · exact Live.relay' hrOn hr hc hp (hS _ h1)
    · simp at hr
  · split at hk
    · rename_i hcOn
      simp only [List.mem_flatMap, List.mem_filter] at hk
      obtain ⟨k, ⟨hk, hsup⟩, hx⟩ := hk
      exact Live.ctrl hcOn hk (hS _ (contains_iff.mp hsup)) hx
    · simp at hk

theorem iterLive_sound (c : Circuit) (closed : String → Bool) (rOn cOn : Bool) :
    ∀ (n : Nat) (S : List String), (∀ x ∈ S, Live c closed rOn cOn x) →
      ∀ x ∈ iterLive c closed rOn cOn n S, Live c closed rOn cOn x
  | 0, S, hS => hS
  | n + 1, S, hS => by
    apply iterLive_sound c closed rOn cOn n
    intro x hx
    simp only [step, List.mem_append, List.mem_filter] at hx
    rcases hx with hx | ⟨hx, _⟩
    · exact hS x hx
    · exact stepAdd_sound hS hx

theorem liveSet_sound (c : Circuit) (closed : String → Bool) (rOn cOn : Bool) :
    ∀ x ∈ liveSet c closed rOn cOn, Live c closed rOn cOn x := by
  apply iterLive_sound
  intro x hx
  simp only [srcNets, List.mem_map] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  exact Live.src hs

theorem pairAdd_hit {S : List String} {p : String × String} (h : p.1 ∈ S) : p.2 ∈ pairAdd S p := by
  simp [pairAdd]; exact Or.inl h

theorem pairAdd_hit' {S : List String} {p : String × String} (h : p.2 ∈ S) : p.1 ∈ pairAdd S p := by
  simp [pairAdd]; exact Or.inr h

/-- A set closed under the rules holds every live net. -/
theorem closedUnder_complete {c : Circuit} {closed : String → Bool} {rOn cOn : Bool} {S : List String}
    (h : closedUnder c closed rOn cOn S = true) {x : String} (hx : Live c closed rOn cOn x) : x ∈ S := by
  simp only [closedUnder, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hsrc, hstep⟩ := h
  have hin : ∀ y ∈ stepAdd c closed rOn cOn S, y ∈ S := fun y hy => contains_iff.mp (hstep y hy)
  induction hx with
  | src hs => exact contains_iff.mp (hsrc _ (List.mem_map.mpr ⟨_, hs, rfl⟩))
  | fuse hf _ ih =>
    apply hin; unfold stepAdd
    simp only [List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inl (Or.inl ⟨_, hf, pairAdd_hit (p := (_, _)) ih⟩))
  | fuse' hf _ ih =>
    apply hin; unfold stepAdd
    simp only [List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inl (Or.inl ⟨_, hf, pairAdd_hit' (p := (_, _)) ih⟩))
  | sw hs hcl hp _ ih =>
    apply hin; unfold stepAdd
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter]
    exact Or.inl (Or.inl (Or.inr ⟨_, ⟨hs, hcl⟩, _, hp, pairAdd_hit ih⟩))
  | sw' hs hcl hp _ ih =>
    apply hin; unfold stepAdd
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter]
    exact Or.inl (Or.inl (Or.inr ⟨_, ⟨hs, hcl⟩, _, hp, pairAdd_hit' ih⟩))
  | relay hrOn hr _ hp _ ihc ih =>
    apply hin; unfold stepAdd
    simp only [List.mem_append, hrOn, ite_true, List.mem_flatMap, List.mem_filter]
    exact Or.inl (Or.inr ⟨_, ⟨hr, contains_iff.mpr ihc⟩, _, hp, pairAdd_hit ih⟩)
  | relay' hrOn hr _ hp _ ihc ih =>
    apply hin; unfold stepAdd
    simp only [List.mem_append, hrOn, ite_true, List.mem_flatMap, List.mem_filter]
    exact Or.inl (Or.inr ⟨_, ⟨hr, contains_iff.mpr ihc⟩, _, hp, pairAdd_hit' ih⟩)
  | ctrl hcOn hk _ ho ih =>
    apply hin; unfold stepAdd
    simp only [List.mem_append, hcOn, ite_true, List.mem_flatMap, List.mem_filter]
    exact Or.inr ⟨_, ⟨hk, contains_iff.mpr ih⟩, ho⟩

/-- A shown fixpoint is exactly the live set. -/
theorem live?_iff {c : Circuit} {closed : String → Bool} {rOn cOn : Bool} {S : List String}
    (h : live? c closed rOn cOn = some S) (x : String) : x ∈ S ↔ Live c closed rOn cOn x := by
  unfold live? at h
  simp only at h
  split at h
  · rename_i hc
    cases h
    exact ⟨liveSet_sound c closed rOn cOn x, closedUnder_complete hc⟩
  · exact nomatch h

/-- More closed switches, more live nets. -/
theorem Live.mono {c : Circuit} {closed closed' : String → Bool} {rOn cOn : Bool}
    (hle : ∀ i, closed i = true → closed' i = true) {x : String} (h : Live c closed rOn cOn x) :
    Live c closed' rOn cOn x := by
  induction h with
  | src hs => exact Live.src hs
  | fuse hf _ ih => exact Live.fuse hf ih
  | fuse' hf _ ih => exact Live.fuse' hf ih
  | sw hs hcl hp _ ih => exact Live.sw hs (hle _ hcl) hp ih
  | sw' hs hcl hp _ ih => exact Live.sw' hs (hle _ hcl) hp ih
  | relay hrOn hr _ hp _ ihc ih => exact Live.relay hrOn hr ihc hp ih
  | relay' hrOn hr _ hp _ ihc ih => exact Live.relay' hrOn hr ihc hp ih
  | ctrl hcOn hk _ ho ih => exact Live.ctrl hcOn hk ih ho

theorem le_openOnly {closed : String → Bool} {x : String} (h : closed x = false) :
    ∀ i, closed i = true → openOnly x i = true := by
  intro i hi
  simp only [openOnly, bne_iff_ne, ne_eq]
  rintro rfl
  rw [h] at hi; exact Bool.noConfusion hi

theorem openOnly_self (x : String) : openOnly x x = false := by simp [openOnly]

/-! ## Statements -/

/-- With `x` open, whatever the other switches, none of `nets` is live. -/
def CutP (c : Circuit) (x : CSwitch) (nets : List String) : Prop :=
  ∀ closed : String → Bool, closed x.id = false → ∀ n ∈ nets, ¬ Live c closed true true n

theorem cut_decides (c : Circuit) (x : CSwitch) (nets : List String) : Decides (cutTri c x nets) (CutP c x nets) := by
  unfold cutTri
  rcases hl : live? c (openOnly x.id) true true with _ | S
  · exact Decides.unknown _
  · dsimp only
    apply Decides.ofBool
    simp only [List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, contains_iff]
    constructor
    · intro hall closed hcl n hn hlive
      exact hall n hn ((live?_iff hl n).mpr (Live.mono (le_openOnly hcl) hlive))
    · intro hcut n hn hS
      exact hcut _ (openOnly_self x.id) n hn ((live?_iff hl n).mp hS)

def WithCircuitP (d : Design) (Q : Circuit → Prop) : Prop :=
  match d.circuit with
  | some c => Q c
  | none => False

theorem withCircuit_decides (d : Design) (f : Circuit → Tri) (Q : Circuit → Prop) (hf : ∀ c, Decides (f c) (Q c)) :
    Decides (withCircuit d f) (WithCircuitP d Q) := by
  unfold withCircuit WithCircuitP
  rcases d.circuit with _ | c
  · exact Decides.unknown _
  · exact hf c

/-- A fuel pump and an ignition load are drawn, and each component in `xs`, opened alone, leaves no supply
net of a load of kinds `ks` live. -/
def ShutP (c : Circuit) (xs : List CSwitch) (ks : List LoadKind) : Prop :=
  (loadsOf c [.fuelPump] ≠ [] ∧ loadsOf c [.ignition] ≠ []) ∧ ∀ x ∈ xs, CutP c x (supplies c ks)

theorem shut_decides (c : Circuit) (xs : List CSwitch) (ks : List LoadKind) : Decides (shutTri c xs ks) (ShutP c xs ks) := by
  unfold shutTri
  split
  · exact Decides.unknown _
  · rename_i h
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.isEmpty_eq_false_iff] at h
    exact (Decides.all fun x _ => cut_decides c x _).congr ⟨fun q => ⟨h, q⟩, fun q => q.2⟩

def IC_9_2_1.Spec (d : Design) : Prop := WithCircuitP d fun c => ShutP c (comps c) protectedKinds
def IC_9_2_2_a.Spec (d : Design) : Prop := WithCircuitP d fun c => ShutP c (comps c) [.fuelPump, .ignition, .injectors]
def IC_9_2_2_b.Spec (d : Design) : Prop :=
  WithCircuitP d fun c => ShutP c (comps c) [.fuelPump, .ignition, .electronicThrottle]
def T_3_3_3.Spec (d : Design) : Prop :=
  WithCircuitP d fun c => ShutP c (switchesOf c .brakeOverTravelSwitch) protectedKinds
def T_9_4_3_b.Spec (d : Design) : Prop := WithCircuitP d fun c => ShutP c (switchesOf c .inertiaSwitch) protectedKinds

theorem IC_9_2_1.decides (d : Design) : Decides (IC_9_2_1.decide d) (IC_9_2_1.Spec d) :=
  withCircuit_decides d _ _ fun c => shut_decides c _ _
theorem IC_9_2_2_a.decides (d : Design) : Decides (IC_9_2_2_a.decide d) (IC_9_2_2_a.Spec d) :=
  withCircuit_decides d _ _ fun c => shut_decides c _ _
theorem IC_9_2_2_b.decides (d : Design) : Decides (IC_9_2_2_b.decide d) (IC_9_2_2_b.Spec d) :=
  withCircuit_decides d _ _ fun c => shut_decides c _ _
theorem T_3_3_3.decides (d : Design) : Decides (T_3_3_3.decide d) (T_3_3_3.Spec d) :=
  withCircuit_decides d _ _ fun c => shut_decides c _ _
theorem T_9_4_3_b.decides (d : Design) : Decides (T_9_4_3_b.decide d) (T_9_4_3_b.Spec d) :=
  withCircuit_decides d _ _ fun c => shut_decides c _ _

/-! ## IC.9.1.1 -/

def ComponentsP (c : Circuit) : Prop :=
  (switchesOf c .primaryMasterSwitch).length = 1 ∧ (switchesOf c .cockpitMainSwitch).length = 1 ∧
    (switchesOf c .brakeOverTravelSwitch).length = 1 ∧ (needsBspd c = true → switchesOf c .bspd ≠ [])

def IC_9_1_1.Spec (d : Design) : Prop := WithCircuitP d ComponentsP

theorem IC_9_1_1.decides (d : Design) : Decides (IC_9_1_1.decide d) (IC_9_1_1.Spec d) :=
  withCircuit_decides d _ _ fun c => Decides.ofBool (by
    unfold componentsOK ComponentsP
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      and_assoc]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, fun hb => by rcases h4 with h4 | h4 <;> simp_all⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, ?_⟩
      cases hb : needsBspd c
      · exact Or.inl rfl
      · exact Or.inr (h4 hb))

/-! ## Exactly one switch of a kind -/

def OneP (c : Circuit) (k : SwitchKind) (Q : CSwitch → Prop) : Prop :=
  match switchesOf c k with
  | [x] => Q x
  | _ => False

theorem oneOf_decides (c : Circuit) (k : SwitchKind) (f : CSwitch → Tri) (Q : CSwitch → Prop)
    (hf : ∀ x, Decides (f x) (Q x)) : Decides (oneOf c k f) (OneP c k Q) := by
  unfold oneOf OneP
  generalize switchesOf c k = l
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · exact Decides.unknown _
  · exact hf x
  · exact Decides.unknown _

theorem onePms_decides (c : Circuit) (f : CSwitch → Tri) (Q : CSwitch → Prop)
    (hf : ∀ x, Decides (f x) (Q x)) : Decides (onePms c f) (OneP c .primaryMasterSwitch Q) := by
  unfold onePms OneP
  generalize switchesOf c .primaryMasterSwitch = l
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · exact Decides.unknown _
  · exact hf x
  · exact Decides.unknown _

/-! ## IC.9.3.2 -/

/-- With the PMS open, whatever the other switches, every live net is a source's own net and no load's supply. -/
def PmsCutP (c : Circuit) (p : CSwitch) : Prop :=
  ∀ closed : String → Bool, closed p.id = false → ∀ n, Live c closed true true n →
    n ∈ srcNets c ∧ n ∉ loadSupplies c

theorem pmsCut_decides (c : Circuit) (p : CSwitch) : Decides (pmsCutTri c p) (PmsCutP c p) := by
  unfold pmsCutTri
  rcases hl : live? c (openOnly p.id) true true with _ | S
  · exact Decides.unknown _
  · dsimp only
    apply Decides.ofBool
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, contains_iff]
    constructor
    · intro hall closed hcl n hlive
      exact hall n ((live?_iff hl n).mpr (Live.mono (le_openOnly hcl) hlive))
    · intro hcut n hS
      exact hcut _ (openOnly_self p.id) n ((live?_iff hl n).mp hS)

def IC_9_3_2_a.Spec (d : Design) : Prop := WithCircuitP d fun c => OneP c .primaryMasterSwitch (PmsCutP c)

theorem IC_9_3_2_a.decides (d : Design) : Decides (IC_9_3_2_a.decide d) (IC_9_3_2_a.Spec d) :=
  withCircuit_decides d _ _ fun c => onePms_decides c _ _ fun p => pmsCut_decides c p

/-- Direct actuation, and each contact pair has a net the sources reach through fuses alone. -/
def PmsDirectP (c : Circuit) (p : CSwitch) : Prop :=
  p.direct = true ∧ p.contacts ≠ [] ∧ ∀ q ∈ p.contacts, Live c fuseOnly false false q.1 ∨ Live c fuseOnly false false q.2

theorem pmsDirect_decides (c : Circuit) (p : CSwitch) : Decides (pmsDirectTri c p) (PmsDirectP c p) := by
  unfold pmsDirectTri
  rcases hl : live? c fuseOnly false false with _ | S
  · exact Decides.unknown _
  · dsimp only
    apply Decides.ofBool
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, Bool.or_eq_true,
      contains_iff, live?_iff hl, PmsDirectP, and_assoc]

def IC_9_3_2_b.Spec (d : Design) : Prop := WithCircuitP d fun c => OneP c .primaryMasterSwitch (PmsDirectP c)

theorem IC_9_3_2_b.decides (d : Design) : Decides (IC_9_3_2_b.decide d) (IC_9_3_2_b.Spec d) :=
  withCircuit_decides d _ _ fun c => onePms_decides c _ _ fun p => pmsDirect_decides c p

/-! ## Declared switch properties -/

theorem typeIn_decides (ts : List SwitchType) (x : CSwitch) :
    Decides (typeIn ts x) (∃ t, x.type = some t ∧ t ∈ ts) := by
  unfold typeIn
  rcases x.type with _ | t
  · exact Decides.unknown _
  · exact Decides.ofBool (by simp)

theorem flagIs_decides (b : Bool) (f : Option Bool) : Decides (flagIs b f) (f = some b) := by
  unfold flagIs
  rcases f with _ | v
  · exact Decides.unknown _
  · exact Decides.ofBool (by simp)

theorem cmsDiameter_decides (x : CSwitch) : Decides (cmsDiameter x) (∃ r, x.diameterMm = some r ∧ 24 ≤ r) := by
  unfold cmsDiameter
  rcases x.diameterMm with _ | r
  · exact Decides.unknown _
  · exact (Decides.ofDecide (24 ≤ r)).congr ⟨fun h => ⟨r, rfl, h⟩, fun ⟨_, h1, h2⟩ => by cases h1; exact h2⟩

def IC_9_4_1_a.Spec (d : Design) : Prop :=
  WithCircuitP d fun c => OneP c .cockpitMainSwitch fun x => ∃ t, x.type = some t ∧ t ∈ [.pushPull, .pushRotate]
def IC_9_4_1_b.Spec (d : Design) : Prop :=
  WithCircuitP d fun c => OneP c .cockpitMainSwitch fun x => ∃ r, x.diameterMm = some r ∧ 24 ≤ r
def T_3_3_2_a.Spec (d : Design) : Prop :=
  WithCircuitP d fun c => OneP c .brakeOverTravelSwitch fun x =>
    x.contacts.length = 1 ∧ ∃ t, x.type = some t ∧ t ∈ [.pushPull, .pushRotate, .flip]
def T_3_3_2_b.Spec (d : Design) : Prop :=
  WithCircuitP d fun c => OneP c .brakeOverTravelSwitch fun x => x.latching = some true
def T_3_3_4.Spec (d : Design) : Prop :=
  WithCircuitP d fun c => OneP c .brakeOverTravelSwitch fun x => x.driverResettable = some false

theorem IC_9_4_1_a.decides (d : Design) : Decides (IC_9_4_1_a.decide d) (IC_9_4_1_a.Spec d) :=
  withCircuit_decides d _ _ fun c => oneOf_decides c _ _ _ fun x => typeIn_decides _ x
theorem IC_9_4_1_b.decides (d : Design) : Decides (IC_9_4_1_b.decide d) (IC_9_4_1_b.Spec d) :=
  withCircuit_decides d _ _ fun c => oneOf_decides c _ _ _ fun x => cmsDiameter_decides x
theorem T_3_3_2_a.decides (d : Design) : Decides (T_3_3_2_a.decide d) (T_3_3_2_a.Spec d) :=
  withCircuit_decides d _ _ fun c => oneOf_decides c _ _ _ fun x =>
    Decides.and (Decides.ofBool (by simp)) (typeIn_decides _ x)
theorem T_3_3_2_b.decides (d : Design) : Decides (T_3_3_2_b.decide d) (T_3_3_2_b.Spec d) :=
  withCircuit_decides d _ _ fun c => oneOf_decides c _ _ _ fun x => flagIs_decides _ _
theorem T_3_3_4.decides (d : Design) : Decides (T_3_3_4.decide d) (T_3_3_4.Spec d) :=
  withCircuit_decides d _ _ fun c => oneOf_decides c _ _ _ fun x => flagIs_decides _ _

/-! ## T.3.3.5 -/

/-- With every switch closed and no controller output counted, both nets of every BOTS contact are live. -/
def BotsFedP (c : Circuit) (x : CSwitch) : Prop :=
  ∀ q ∈ x.contacts, Live c (fun _ => true) true false q.1 ∧ Live c (fun _ => true) true false q.2

theorem botsFed_decides (c : Circuit) (x : CSwitch) : Decides (botsFedTri c x) (BotsFedP c x) := by
  unfold botsFedTri
  rcases hl : live? c (fun _ => true) true false with _ | S
  · exact Decides.unknown _
  · dsimp only
    apply Decides.ofBool
    simp only [List.all_eq_true, Bool.and_eq_true, contains_iff, live?_iff hl, BotsFedP]

def T_3_3_5.Spec (d : Design) : Prop :=
  WithCircuitP d fun c => OneP c .brakeOverTravelSwitch fun x => ShutP c [x] protectedKinds ∧ BotsFedP c x

theorem T_3_3_5.decides (d : Design) : Decides (T_3_3_5.decide d) (T_3_3_5.Spec d) :=
  withCircuit_decides d _ _ fun c => oneOf_decides c _ _ _ fun x =>
    Decides.and (shut_decides c [x] _) (botsFed_decides c x)

/-! ## T.9.4 -/

def T_9_4_1.Spec (d : Design) : Prop := WithCircuitP d fun c => switchesOf c .inertiaSwitch ≠ []

theorem T_9_4_1.decides (d : Design) : Decides (T_9_4_1.decide d) (T_9_4_1.Spec d) :=
  withCircuit_decides d _ _ fun c => Decides.ofBool (by simp)

def T_9_4_3_c.Spec (d : Design) : Prop :=
  WithCircuitP d fun c => ∀ x ∈ switchesOf c .inertiaSwitch, x.latching = some true

theorem T_9_4_3_c.decides (d : Design) : Decides (T_9_4_3_c.decide d) (T_9_4_3_c.Spec d) :=
  withCircuit_decides d _ _ fun c => Decides.all fun x _ => flagIs_decides _ _

/-! ## Evidence -/

def IC_9_1_2.Spec (_ : Design) : Prop := True
def IC_9_1_3.Spec (_ : Design) : Prop := True
def T_9_4_2.Spec (_ : Design) : Prop := True
def T_9_4_3_a.Spec (_ : Design) : Prop := True
theorem IC_9_1_2.decides (d : Design) : Decides (IC_9_1_2.decide d) (IC_9_1_2.Spec d) := Decides.unknown _
theorem IC_9_1_3.decides (d : Design) : Decides (IC_9_1_3.decide d) (IC_9_1_3.Spec d) := Decides.unknown _
theorem T_9_4_2.decides (d : Design) : Decides (T_9_4_2.decide d) (T_9_4_2.Spec d) := Decides.unknown _
theorem T_9_4_3_a.decides (d : Design) : Decides (T_9_4_3_a.decide d) (T_9_4_3_a.Spec d) := Decides.unknown _

end Chassis
