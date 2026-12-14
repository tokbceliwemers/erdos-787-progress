import Erdos787Analytic.Sub569Trim
import Erdos787Analytic.Sub457Iter

/- A terminal configuration, or the exact row/grid input to the new increments.
   The numerical collision margin is an explicit hypothesis. -/
namespace RootTerminal569
open Finset Erdos787Analytic RootTrim569
open Erdos787Analytic.Sub440Config Erdos787Analytic.Sub457Iter
open Erdos787Analytic.Sub562Rowcarrier Erdos787Analytic.Sub556C2gain
open Erdos787Analytic.Sub445G2k Erdos787Analytic.Sub446Cor
set_option maxHeartbeats 1500000
variable {N k : ℕ} [NeZero N]
local notation "G" => ZMod N

def Found (k : ℕ) (S : Finset G) : Prop :=
  ∃ a : Fin k → G, (∀ i, a i ∈ S) ∧ Function.Injective a ∧
    ∀ i j, i < j → ∃ z ∈ S, a i + a j = z + z

theorem pull {S S' : Finset G} {b : G} (h : ∀ x ∈ S', x+b ∈ S)
    (ht : Found k S') : Found k S := by
  obtain ⟨a,ha,hi,hz⟩ := ht
  refine ⟨fun i => a i+b,fun i => h _ (ha i),fun _ _ he => hi (add_right_cancel he),?_⟩
  intro i j hij
  obtain ⟨z,hz,he⟩ := hz i j hij
  refine ⟨z+b,h _ hz,?_⟩
  rw [add_add_add_comm, he, add_add_add_comm z z b b]

def Grid (V Q B : Fin k → Finset G) (p : ℕ) : Prop :=
  ∃ i j, i < j ∧ ∃ X Y, Kept k (V i) X ∧ Kept k (V j) Y ∧
    ∃ R s : ℕ, ((R = 2 ∧ s = (9216 * k ^ 2) * (p+1)) ∨
                (R = 2*k ∧ s = k*p)) ∧
      (1 + ((2:ℝ)^((p:ℝ)/2)-1))^R <
        uniformGridRawMoment R s (Sub436Prefix435.normalized
          (Edge442 (Q j) X Y) (((Q j).card:ℝ)*((B j).card:ℝ)⁻¹)⁻¹)

theorem terminal569 (hk : 0 < k) (V Q B : Fin k → Finset G)
    (hv : ∀ i, (V i).Nonempty) (S : Finset G) (b : G)
    (hV : ∀ i, ∀ y ∈ V i, b+y ∈ S)
    (hQ : ∀ i, ∀ z ∈ Q i, ∃ y, b+y ∈ S ∧ z = y+y)
    {m p : ℕ} (hm : 0 < m) (hsize : ∀ i Y, Kept k (V i) Y → m ≤ Y.card)
    {L : ℝ} (hL : 1 ≤ L) (hp : 2 ≤ p) (he : Even p)
    (hpow : ((4 * L) ^ k) ^ 3 ≤ (2 : ℝ) ^ p)
    (hγ : ∀ j, 0 < gamma497 (Q j) (B j))
    (hγL : ∀ j, (gamma497 (Q j) (B j))⁻¹ ≤ L)
    (hdom : (Fintype.card (CollisionPair k) : ℝ) / (m:ℝ) <
      (1 / (2:ℝ)^k) * gammaProd438 (fun j => gamma497 (Q j) (B j))) :
    Found k S ∨ Bad V Q B ∨ Grid V Q B p := by
  classical
  rcases trim569 hk V Q B hv with hb | ⟨X,hX,hrow⟩
  · exact Or.inr (Or.inl hb)
  let γ := fun j => gamma497 (Q j) (B j)
  let K := kernel455 X Q γ
  have splitG (i j : Fin k) (hij : i < j) (R s : ℕ)
      (hs : (R = 2 ∧ s = (9216*k^2)*(p+1)) ∨ (R=2*k ∧ s=k*p))
      (hg : (1 + ((2:ℝ)^((p:ℝ)/2)-1))^R < uniformGridRawMoment R s (K i j)) :
      Grid V Q B p := by
    refine ⟨i,j,hij,X i,X j,hX i,hX j,R,s,hs,?_⟩
    dsimp only [K] at hg
    rw [kernel455_eq_normalized496] at hg
    simpa only [γ,gamma497,div_eq_mul_inv] using hg
  by_cases c : ∀ i j, i < j → uniformGridRawMoment 2 ((9216*k^2)*(p+1)) (K i j) ≤ (2:ℝ)^(p+1)
  · by_cases g : ∀ i j, i < j → uniformGridRawMoment (2*k) (k*p) (K i j) ≤ (2:ℝ)^(k*p)
    · left
      have hz : 1/(2:ℝ)^k ≤ Z438 X Q γ := by
        apply terminal_Z455 (fun i => (hX i).2.1) hL hp he hpow
          (kernel455_bounds455 hL hγL hγ) _ c g
        intro i j hij x
        have hr := hrow i j hij _ x.2
        rw [disc_eq_weighted497] at hr
        exact hr
      let T := univ.filter (fun y : G => b+y ∈ S)
      have hxt : ∀ i, X i ⊆ T := fun i y hy => mem_filter.mpr
        ⟨mem_univ _,hV i y ((hX i).1 hy)⟩
      have hqt : ∀ j, ∀ w ∈ Q j, ∃ z ∈ T, w=z+z := by
        intro j w hw
        obtain ⟨y,hy,heq⟩ := hQ j w hw
        exact ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,heq⟩
      have ht : Found k T := config438_of_count hm (fun i => hsize _ _ (hX i))
        hγ hxt hqt hz hdom
      exact pull (b:=b) (fun y hy => by rw [add_comm];exact (mem_filter.mp hy).2) ht
    · push Not at g
      obtain ⟨i,j,hij,hg⟩ := g
      refine Or.inr (Or.inr (splitG i j hij (2*k) (k*p) (Or.inr ⟨rfl,rfl⟩) ?_))
      have eq : (1 + ((2:ℝ)^((p:ℝ)/2)-1))^(2*k) = (2:ℝ)^(k*p) := by
        rw [pow_mul,c2_threshold496,← pow_mul,mul_comm]
      rwa [eq]
  · push Not at c
    obtain ⟨i,j,hij,hc⟩ := c
    refine Or.inr (Or.inr (splitG i j hij 2 _ (Or.inl ⟨rfl,rfl⟩) ?_))
    rw [c2_threshold496]
    exact lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (by omega)) hc

#print axioms pull
#print axioms terminal569
end RootTerminal569