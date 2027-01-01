import Opn.CertsV.K0.Assembly
import Opn.CertsV.K1.Assembly
import Opn.CertsV.K2.Assembly
import Opn.CertsV.K3.Assembly
import Opn.CertsV.K4.Assembly
import Opn.CertsV.K5.Assembly
import Opn.CertsV.K6.Assembly

/-!
# ω(N) ≥ 7 for odd perfect N from the certificates with the valuation rules (VR, VRU) and SCAN

Same statement as `Opn.odd_perfect_omega_ge_seven`, from the new certificates `Opn/CertsV`
(k = 6: 7,662 nodes instead of 443,373).
-/

theorem Opn.odd_perfect_omega_ge_seven_v (N : ℕ) (ho : Odd N) (hp : N.Perfect) :
    7 ≤ N.primeFactors.card := by
  have h0 := Opn.Cert.CertsV.K0.omega_ne N ho hp
  have h1 := Opn.Cert.CertsV.K1.omega_ne N ho hp
  have h2 := Opn.Cert.CertsV.K2.omega_ne N ho hp
  have h3 := Opn.Cert.CertsV.K3.omega_ne N ho hp
  have h4 := Opn.Cert.CertsV.K4.omega_ne N ho hp
  have h5 := Opn.Cert.CertsV.K5.omega_ne N ho hp
  have h6 := Opn.Cert.CertsV.K6.omega_ne N ho hp
  omega
