import HanbaliFormalKernel
import Usul.Muamalat

namespace Hanbali.Muamalat

/-- Four screening categories requested for the initial profile.
    The list is an initial, not exhaustive, contract-validity taxonomy. -/
structure Screening where
  riba : GuardState
  gharar : GuardState
  jahalah : GuardState
  coercion : GuardState

/-- Here satisfied = checked clear; blocked = identified defect. -/
def Screening.allClear (s : Screening) : Prop :=
  s.riba = .satisfied ∧ s.gharar = .satisfied ∧
  s.jahalah = .satisfied ∧ s.coercion = .satisfied

def Screening.hasDefect (s : Screening) : Prop :=
  s.riba = .blocked ∨ s.gharar = .blocked ∨
  s.jahalah = .blocked ∨ s.coercion = .blocked

instance (s : Screening) : Decidable s.allClear := by
  unfold Screening.allClear
  infer_instance

instance (s : Screening) : Decidable s.hasDefect := by
  unfold Screening.hasDefect
  infer_instance

/-- Candidate acceptance is a screening result, not validity or authorization. -/
inductive ScreeningResult where
  | defectFound | unresolved | candidateClear
  deriving DecidableEq, Repr

def screen (coverage : Coverage) (s : Screening) : ScreeningResult :=
  if s.hasDefect then .defectFound
  else if s.allClear then
    match coverage with
    | .certified => .candidateClear
    | .incomplete => .unresolved
  else .unresolved

theorem defect_blocks (coverage : Coverage) (s : Screening) (h : s.hasDefect) :
    screen coverage s = .defectFound := by simp [screen, h]

theorem unknown_or_incomplete_never_clears (s : Screening) :
    screen .incomplete s ≠ .candidateClear := by
  unfold screen
  split
  · decide
  · split <;> decide

theorem incomplete_screen_never_clears (coverage : Coverage) (s : Screening)
    (h : ¬s.allClear) : screen coverage s ≠ .candidateClear := by
  simp [screen, h]
  split <;> decide

/-- The initial screen additionally requires affirmative consent facts from
    the existing IDA exchange model. Gate success is not full contract validity. -/
def screenExchange (coverage : Coverage) (s : Screening) (e : Usul.Muamalat.Exchange) :
    ScreeningResult :=
  if e.consentA && e.consentB then screen coverage s else .defectFound

theorem candidate_requires_consent (coverage : Coverage) (s : Screening)
    (e : Usul.Muamalat.Exchange)
    (h : screenExchange coverage s e = .candidateClear) :
    Usul.Muamalat.Exchange.gate.Holds e := by
  have hc : (e.consentA && e.consentB) = true := by
    by_cases ht : (e.consentA && e.consentB) = true
    · exact ht
    · simp [screenExchange, ht] at h
  simp only [Bool.and_eq_true] at hc
  exact Usul.Muamalat.q12_mutual_consent_suffices e hc.1 hc.2

example : screenExchange .certified ⟨.satisfied, .satisfied, .satisfied, .satisfied⟩
    ⟨true, false⟩ = .defectFound := by decide

example : screen .certified ⟨.satisfied, .satisfied, .satisfied, .satisfied⟩ =
  .candidateClear := by decide
example : screen .certified ⟨.satisfied, .unknown, .satisfied, .satisfied⟩ =
  .unresolved := by decide
example : screen .certified ⟨.unknown, .satisfied, .blocked, .satisfied⟩ =
  .defectFound := by decide
example : screen .incomplete ⟨.satisfied, .satisfied, .satisfied, .satisfied⟩ =
  .unresolved := by decide

#print axioms candidate_requires_consent
#print axioms defect_blocks
#print axioms unknown_or_incomplete_never_clears
#print axioms incomplete_screen_never_clears

end Hanbali.Muamalat
