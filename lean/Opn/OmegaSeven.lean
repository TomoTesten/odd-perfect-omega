import Opn.OmegaSix
import Opn.Certs.K6.Assembly

/-!
# An odd perfect number has at least seven distinct prime factors (machine-checked)

Pomerance (1974).  Here: certificate trees evaluated by the Lean kernel (`decide +kernel`),
soundness by `Opn.Cert.check_sound`.
-/

theorem Opn.odd_perfect_omega_ge_seven (N : ℕ) (ho : Odd N) (hp : N.Perfect) :
    7 ≤ N.primeFactors.card := by
  have h6 := Opn.Cert.K6.omega_ne N ho hp
  have := Opn.odd_perfect_omega_ge_six N ho hp
  omega
