# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Barber–Gillespie–Taylor’s monotonicity question for sequential tight purification circuits

## Original statement

    Is the average output error of every tight $(n,k,e)$ purification circuit executed with one gate per round nondecreasing in each of the four error probabilities $p_0,p_I,p_C,p_T$?
    
    For a fixed circuit and fixed output positions, compare any two admissible parameter vectors that agree in three coordinates. If the remaining coordinate is at least as large in the second vector, must its $p_{\mathrm{out}}$ be at least as large? The Lean target asserts this for all four choices of coordinate. A one-gate round is a valid schedule in the paper’s model, so a counterexample with this schedule also answers the paper’s universal question.

## Source or original work

    Ben Barber, Neil I. Gillespie, and J. M. Taylor, Post-selection-free preparation of high-quality physical qubits, Quantum 7, 994 (2023). arXiv:2209.05391v3. DOI 10.22331/q-2023-05-04-994. §3.2 “Monotonicity”, PDF p. 20, final paragraph beginning “We conjecture that it should be possible to prove monotonicity” and ending “We leave this as an open question.”

## Definitions and assumptions

    Take natural numbers $n,k,e$ with $1\le k\le n$ and $1\le e\le n$. A circuit is an ordered list of CNOT and Toffoli gates on $n$ qubits, with distinct qubits within each gate and exactly $k$ designated output positions. In the absence of noise, every input bit string of Hamming weight at most $e$ must map to a string that is zero in all designated output positions. Tightness means
    $$
    \sum_{j=0}^e \binom{n}{j}=2^{n-k}.
    $$
    
    Each input qubit is independently prepared in state $1$ with probability $p_0$ and in state $0$ otherwise. In each round apply the ideal gate, then replace the bits on its support by a uniformly random bit string with probability $p_C$ for a CNOT or $p_T$ for a Toffoli. Each idle qubit is independently replaced by a uniformly random bit with probability $p_I$ in that round. All error events are independent. Both parameter vectors satisfy $0\le p_0<1/2$ and $p_I,p_C,p_T\in[0,1]$. The quantity $p_{\mathrm{out}}$ is the expected number of designated output bits equal to $1$, divided by $k$.
