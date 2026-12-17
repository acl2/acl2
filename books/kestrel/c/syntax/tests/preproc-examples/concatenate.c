#define F(x, y) x ## y
#define FF(x, y) F(x, y)
#define G a b c
#define H d e
#define X foo %:%: bar
#define Y foo%:%:baz

FF(G, H);
F(x33, 4);
F(6e+, 8P-);
F(>>, =);
X;
Y;
