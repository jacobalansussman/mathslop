# Correction to the history proof and replacement certificate

Use this argument in place of the final transition in (1) of *Nine columns for the Ingleton bound*, its predecessor in *Ledger* and any later appeal to that transition. The third displayed equality block at the boundary of pages 3 and 4 of the nine-column draft combines two increments. For retained columns $R$ containing $X$ the correct identity is

$$
I(N;R\mid YD)+I(N;D\mid YX)=I(N;DR\mid Y)-I(N;X\mid Y)+I(N;X\mid YD).
$$

The last summand was missing. The historical scripts expand linear combinations of assumed rows and cannot detect this omission. The new calculation omits the combined transition altogether. The older nine-column conclusion (9) follows from the stronger inequality below, including the implication that equality in (9) forces both $\epsilon$ and $\theta$ to vanish. The intermediate claims of historical drafts are not all needed or reestablished.

## Replacement

Use the nine-column notation, conditioning throughout on $G$. At step $i$ let $C=C_i$, $R=\mathcal R_{i+1}$, $A=A_i$, $B=B_i$, $Z=Z_i$, $N=A_{i+1}$ and $Y=ZB$. Given $AD$, $C$ and $R$ are independent. The fresh pivot $B$ uses only $A,C$. Thus $C$ and $R$ remain independent given $ADB$, and $B$ is independent of $(Z,R)$ given $ADC$. Two expansions give

$$
P_i=z_i+I(Z;R\mid ADB)+I(C;R\mid ADBZ).
$$

The redraw of $N$ gives, with $s=i+1$,

$$
P_s+R_s=I(Z;R\mid ADB)+I(N;R\mid BD).
$$

Indeed $P_s=I(Y;R\mid ND)$, the pairs $(N,R)$ and $(A,R)$ have the same law given $BD$, and $I(N;Y\mid BDR)=0$. Each column $X$ in $R$ satisfies $I(N;X\mid BD)=\epsilon$ and they are independent given $NBD$. Consequently

$$
P_s+R_s\le P_i-z_i+(9-i)\epsilon.
$$

Combine this with the separate exact increment for $L_s-z_s$, the elementary bounds, (3) and (6) of the nine-column paper. The file [weights.json](weights.json) specifies the 71 multipliers, and [history.py](history.py) expands them. Division by 30 gives

$$
270544\epsilon-3397\mathsf a+4011\mathsf b-33691\theta\ge0.
$$

Multiplication by 434 saves $6801\epsilon+434\theta$ over the older (9). In particular this proves the input to the *Recursive bound* certificate independently of the faulty transition. With the replacement stage files the bound improves to

$$
M\le\frac{432107668538204332251338463573}{2943651896491993647161785843222}<0.146793059686560.
$$

Extract all numbered archives into a clean directory, then copy this folder into it as a sibling of Ledger, Feedback and Discount. Run `python3 -I ColumnLoss/check.py` and `python3 -I ColumnLoss/independent.py`. These check the history combination and the two stage expansions. The analytic steps require independent review.
