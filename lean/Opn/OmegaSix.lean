import Opn.Certs.K0.Assembly
import Opn.Certs.K1.Assembly
import Opn.Certs.K2.Assembly
import Opn.Certs.K3.Assembly
import Opn.Certs.K4.Assembly
import Opn.Certs.K5.Assembly

/-!
# An odd perfect number has at least six distinct prime factors (machine-checked)

Every step is checked by the Lean kernel: the certificate trees `Opn.Cert.K{k}` are evaluated
by `decide +kernel`, and `Opn.Cert.check_sound` proves the checker sound.
-/

theorem Opn.odd_perfect_omega_ge_six (N : ℕ) (ho : Odd N) (hp : N.Perfect) :
    6 ≤ N.primeFactors.card := by
  have h0 := Opn.Cert.K0.omega_ne N ho hp
  have h1 := Opn.Cert.K1.omega_ne N ho hp
  have h2 := Opn.Cert.K2.omega_ne N ho hp
  have h3 := Opn.Cert.K3.omega_ne N ho hp
  have h4 := Opn.Cert.K4.omega_ne N ho hp
  have h5 := Opn.Cert.K5.omega_ne N ho hp
  omega
